-- Prove2me | Theorems.hex_63.hex_52.Thm_PauliPureTomo_lemma_12
-- name    : PauliPureTomo.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:13.344988+00:00
-- url     : https://prove2.me/theorems/6352c9c8-6d5d-5954-83be-01b2cfc1568f
-- title:
--   Lemma 12 (corrected: Find-Coeffs success premise) — node distance invariant
-- statement:
--   Let $n\ge0$, $\varepsilon\in(0,1)$, $|\psi\rangle$ an $n$-qubit pure state, $P_{\ell,\varepsilon'}$ any family of query lists, Find-Coeffs any procedure that always returns coefficients with $|\hat\alpha_{x0}|^2+|\hat\alpha_{x1}|^2=1$, and fix a measurement list and its outcomes. Suppose
--
--   1. (the event of Lemma 11) every node $x$ with $p_x>0$ and $\varepsilon_x<2$ meets the if-condition of Algorithm 2 at some $\varepsilon'\in E$ with $\varepsilon'\le0.01\varepsilon_x$; and
--   2. (success of every Find-Coeffs call) whenever Algorithm 2 calls Find-Coeffs at a node $x$ with $p_x>0$ at some $\varepsilon'\le0.1\varepsilon_x$ and the child estimates satisfy the hypotheses of Lemma 5, $d_F(|\hat\psi_{xb}\rangle,|\psi_{xb}\rangle)\le(n-\ell)\sqrt{\varepsilon_{xb}}$ for $p_{xb}>0$, the glued estimate satisfies $d_F(|\hat\psi_x\rangle,|\psi_x\rangle)\le(n-\ell+1)\sqrt{\varepsilon_x}$.
--
--   Then for every level $\ell\le n$ and node $x\in\{0,1\}^\ell$ with $p_x>0$ (so $\varepsilon_x=2^{-\ell}\varepsilon/p_x$), the estimate $|\hat\psi_x\rangle$ of Algorithm 2 satisfies
--   $$d_F(|\psi_x\rangle,|\hat\psi_x\rangle)\le(n-\ell+1)\sqrt{\varepsilon_x}.$$
--
--   Differences from the source:
--   - correction: “under the high-probability event of Lemma 11” → on the event of Lemma 11 for every node with $\varepsilon_x<2$ AND the success event of every Find-Coeffs call (premise 2), for a Find-Coeffs returning unit coefficients; reason: Lemma 11’s event does not control Find-Coeffs’ own failure probability $\delta$ (Lemma 5), so as printed the invariant can fail on that event; the proof (“guarantees that the conclusion of Lemma 5 applies”) uses exactly premise 2; Find-Coeffs returns $(\cos\hat\theta,e^{i\hat\gamma}\sin\hat\theta)$ (p. 11). Excluded: runs in which some Find-Coeffs call fails
--   - correction: Algorithm 2 as printed (`return Fail` inside the loop over $\varepsilon^\prime$; leaves not initialised) → Find-Coeffs at the first qualifying $\varepsilon^\prime$, default $(1,0)$ when none qualifies, leaves $=1$, repaired grid $E$; reason: as printed the algorithm fails at the first $\varepsilon^\prime$ without data even when a larger one has data, and the base case $\ell=n$ of the proof needs leaf estimates
--   - reading: “at least 1 outcome labeled $(\ell,x,P,\cdot)$ … the first outcome if there are multiple” → at least as many outcomes labelled $(\ell,x,P,\cdot)$ as the multiplicity of $P$ in $P_{\ell,\varepsilon^\prime}$; the $r$-th outcome answers the $r$-th occurrence; reason: Find-Coeffs’ queries form a multiset (Theorem 15 queries each index $m_j$ times) and need independent answers
--   - generalization: Algorithm 2 with the Find-Coeffs of Lemma 5 on the outcomes of Algorithm 1 → any Find-Coeffs implementation with unit outputs, any query family, any measurement list and outcome record; reason: the invariant is a deterministic consequence of premises 1–2; the paper’s run is an instance
--   - encoding: every node $x$ → nodes with $p_x>0$; reason: $|\psi_x\rangle$ and $\varepsilon_x$ are undefined (infinite) at $p_x=0$; nodes are indexed by $k=n-\ell$ remaining qubits
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 12, p. 13

import Mathlib
import Definitions.hex_6b.hex_d6.Def_PauliPureTomo_estimate

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Lemma 12 (node distance invariant), arXiv:2601.04444v2, p. 13, corrected: on the event of
Lemma 11 for every node with `ε_x < 2` (`h11`) and the success events of every Find-Coeffs call
(`hFC`: whenever Algorithm 2 calls it at `ε′ ≤ 0.1 ε_x` with children meeting the hypotheses of
Lemma 5, the glued estimate meets Lemma 5's bound), and for a Find-Coeffs that always returns
unit coefficients (`hunit`), every node with `p_x > 0` at level `ℓ = n − k` satisfies
`d_F(|ψ_x⟩, |ψ̂_x⟩) ≤ (n − ℓ + 1)√ε_x`. -/
theorem lemma_12 (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (ψ : Vec n) (hψ : IsUnitVec ψ)
    (Q : QueryFamily) (FC : FindCoeffs) (M : List MPair) (o : Fin M.length → Qubits n)
    (h11 : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ x : Fin (n - k) → Bool,
      0 < prefixWeight ψ x → epsNode ε ψ x < 2 →
        ∃ ε' ∈ epsGrid n ε, ε' ≤ 0.01 * epsNode ε ψ x ∧ Ready M o Q k x ε')
    (hunit : ∀ (m : ℕ) (φ₀ φ₁ : Vec m) (ε' : ℝ) (ans : List Bool),
      Complex.normSq (FC m φ₀ φ₁ ε' ans).1 + Complex.normSq (FC m φ₀ φ₁ ε' ans).2 = 1)
    (hFC : ∀ k : ℕ, k + 1 ≤ n → ∀ x : Fin (n - (k + 1)) → Bool, 0 < prefixWeight ψ x →
      ∀ ε' : ℝ, firstReady M o Q ε (k + 1) x = some ε' → ε' ≤ 0.1 * epsNode ε ψ x →
        (∀ b : Bool, 0 < prefixWeight ψ (childPrefix x b) →
          dF (estimate FC Q ε M o k (childPrefix x b)) (condState ψ k (childPrefix x b)) ≤
            ((k : ℝ) + 1) * Real.sqrt (epsNode ε ψ (childPrefix x b))) →
        dF (estimate FC Q ε M o (k + 1) x) (condState ψ (k + 1) x) ≤
          ((k : ℝ) + 2) * Real.sqrt (epsNode ε ψ x)) :
    ∀ k : ℕ, k ≤ n → ∀ x : Fin (n - k) → Bool, 0 < prefixWeight ψ x →
      dF (condState ψ k x) (estimate FC Q ε M o k x) ≤
        ((k : ℝ) + 1) * Real.sqrt (epsNode ε ψ x) := by sorry

end PauliPureTomo
