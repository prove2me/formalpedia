-- Prove2me | Theorems.hex_6d.hex_70.Thm_GeneralQPA_lemma_S2_3
-- name    : GeneralQPA.lemma_S2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:14.34342+00:00
-- url     : https://prove2.me/theorems/6d70a2d6-b38c-5c66-b49d-84567d6d2c75
-- title:
--   Lemma S2.3 — SW averaging of uniform sector-wise expansions
-- statement:
--   Let $p$ be a nondegenerate sorted spectrum ($p_1>\dots>p_d\ge0$, $\sum_i p_i=1$), let $0<\epsilon<\min_{i<j}(p_i-p_j)$, and let $R_\epsilon$ be the typical region of normalized diagrams $[\bar\varsigma]=[\varsigma]/n$ in the Weyl chamber with all normalized row gaps $\ge\epsilon$ (and $\varsigma_d=0$ when $p_d=0$). Under the Schur–Weyl distribution $\mathrm{SW}(p,n)$:
--
--   1. the atypical event has exponentially small probability, $\Pr_{\mathrm{SW}(p,n)}[[\bar\varsigma]\notin R_\epsilon]=O^{(n)}_{d,p,\epsilon}(e^{-n})$;
--   2. if a sector-wise utility $0\le f_n\le1$ satisfies $f_n([\bar\varsigma])=1-c([\bar\varsigma])/n+o_{d,p,\epsilon}(n^{-1})$ uniformly on $R_\epsilon$, with $c$ Lipschitz on $R_\epsilon$ with a constant $L_{d,p,\epsilon}$ uniform over all other parameters (such as $R$), then
--   $$\big\langle f_n([\bar\varsigma])\big\rangle_{\mathrm{SW}(p,n)}=1-\frac{c(p)}{n}+o_{d,p,\epsilon}(n^{-1});$$
--   3. likewise, if $f_n=C([\bar\varsigma])+o_{d,p,\epsilon}(1)$ uniformly on $R_\epsilon$ with $C$ Lipschitz, then $\langle f_n\rangle_{\mathrm{SW}(p,n)}=C(p)+o_{d,p,\epsilon}(1)$.
--
--   All remainders are uniform in the extra parameters. The lemma transfers sector-wise asymptotics to the overall utilities (Theorems S4.10, S4.12, S4.19, S4.31).
--
--   **Formalization Note** Extra parameters are an arbitrary index type $\Theta$ with one Lipschitz constant (Euclidean norm); $o$- and $O$-terms are written with explicit quantifiers as in Section S1 A.
--
--   Differences from the source:
--   - reading: f_n and c with 'uniformly over all other parameters such as R' → families indexed by an arbitrary type Θ, one Lipschitz constant L for all θ, the o-hypothesis and the conclusions uniform in θ; reason: the uniformity stated in the lemma and used by Theorems S4.19 and S4.31
--   - reading: p a fixed nondegenerate spectrum, ε small enough that p ∈ R_ε → p sorted and strictly decreasing, 0 < ε < min_{i<j} D_{i,j}; reason: Eq. (35) and the standing assumption of the asymptotic sections; with ε = min D the atypical probability does not decay
--   - reading: c Lipschitz on R_ε → Lipschitz for the Euclidean norm ‖·‖₂; reason: the norm of Lemma S4.18, Eq. (S180)
--   - encoding: O^{(n)}_{d,p,ε}(exp(−n)) and o_{d,p,ε}(n^{−1}), o(1) → ∃ K, κ > 0, N with Pr ≤ K e^{−κn} for n ≥ N; ∀ η > 0 ∃ N with |error| ≤ η/n (resp. ≤ η) for n ≥ N; reason: Section S1 A, Eqs. (S0a)–(S0c)
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S2.3, p. 9 (PDF 25)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S2.3 (SW averaging of uniform sector-wise expansions), PDF 25. For a nondegenerate
sorted spectrum `p` and `0 < ϵ < min_{i<j} D_{i,j}`:
(S32) the atypical event has exponentially small SW probability;
(S34) a uniform first-order expansion `f_n = 1 − c([ς̄])/n + o(n^{−1})` on `R_ϵ` with a coefficient
`c` Lipschitz on `R_ϵ` (one constant `L` for all values of the extra parameter `θ`, e.g. `R`)
averages to `1 − c(p)/n + o(n^{−1})`; (S35) likewise `f_n = C([ς̄]) + o(1)` averages to
`C(p) + o(1)`. All `o`-terms are uniform in `θ`. -/
theorem lemma_S2_3 {d : ℕ} (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (hpd : StrictAnti p)
    (ϵ : ℝ) (hϵ : 0 < ϵ) (hϵp : ∀ i j : Fin d, i < j → ϵ < p i - p j) :
    (∃ K κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n ≥ N,
      swPr p n (fun ς => normalized ς n ∉ typicalRegion p ϵ) ≤ K * Real.exp (-κ * n)) ∧
    (∀ (Θ : Type) (f : Θ → ℕ → YD d → ℝ) (c : Θ → (Fin d → ℝ) → ℝ) (L : ℝ),
      (∀ θ n ς, 0 ≤ f θ n ς ∧ f θ n ς ≤ 1) →
      (∀ θ, ∀ x ∈ typicalRegion p ϵ, ∀ y ∈ typicalRegion p ϵ, |c θ x - c θ y| ≤ L * l2dist x y) →
      (∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ θ, ∀ ς ∈ partitionsOf d n,
        normalized ς n ∈ typicalRegion p ϵ →
          |f θ n ς - (1 - c θ (normalized ς n) / n)| ≤ η / n) →
      ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ θ, |swAvg p n (f θ n) - (1 - c θ p / n)| ≤ η / n) ∧
    (∀ (Θ : Type) (f : Θ → ℕ → YD d → ℝ) (C : Θ → (Fin d → ℝ) → ℝ) (L : ℝ),
      (∀ θ n ς, 0 ≤ f θ n ς ∧ f θ n ς ≤ 1) →
      (∀ θ, ∀ x ∈ typicalRegion p ϵ, ∀ y ∈ typicalRegion p ϵ, |C θ x - C θ y| ≤ L * l2dist x y) →
      (∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ θ, ∀ ς ∈ partitionsOf d n,
        normalized ς n ∈ typicalRegion p ϵ → |f θ n ς - C θ (normalized ς n)| ≤ η) →
      ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ θ, |swAvg p n (f θ n) - C θ p| ≤ η) := by sorry

end GeneralQPA
