-- Prove2me | Theorems.hex_75.hex_5e.Thm_PauliPureTomo_lemma_5
-- name    : PauliPureTomo.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:07.849529+00:00
-- url     : https://prove2.me/theorems/755e77e6-6462-5659-a29d-1253e76023af
-- title:
--   Lemma 5 — Find-Coeffs: gluing two branch estimates from Pauli measurements
-- statement:
--   Let $m\ge0$, $\varepsilon^*\in(0,1]$ and $\delta\in(0,1)$. There is an algorithm (the same programs for every $m$) whose quantum access is a list of Pauli observables on $m+1$ qubits drawn from $(m,\varepsilon^*,\delta)$ alone before any measurement, each measured on a fresh copy of $|\psi_x\rangle$, with the following property. Let $|\psi_x\rangle$ be an $(m+1)$-qubit pure state ($m+1=n-\mathrm{len}(x)$) with branch weights $w_b=p_{xb}/p_x$ and normalized branches $|\psi_{xb}\rangle$, let $\varepsilon_x>0$ with $\varepsilon^*\le0.1\varepsilon_x$, and set $\varepsilon_{xb}=\varepsilon_x/(2w_b)$ (which is $\varepsilon/(2^{\ell+1}p_{xb})$). If the $m$-qubit pure states $|\hat\psi_{x0}\rangle,|\hat\psi_{x1}\rangle$ satisfy
--   $$d_F(|\hat\psi_{xb}\rangle,|\psi_{xb}\rangle)\le(n-\mathrm{len}(x))\sqrt{\varepsilon_{xb}}\qquad(w_b>0),$$
--   then with probability at least $1-\delta$ the algorithm outputs $\hat\alpha_{x0},\hat\alpha_{x1}\in\mathbb C$ with $|\hat\alpha_{x0}|^2+|\hat\alpha_{x1}|^2=1$ and
--   $$d_F\big(\hat\alpha_{x0}|0\rangle\otimes|\hat\psi_{x0}\rangle+\hat\alpha_{x1}|1\rangle\otimes|\hat\psi_{x1}\rangle,\;|\psi_x\rangle\big)\le(n-\mathrm{len}(x)+1)\sqrt{\varepsilon_x}.$$
--   It consumes at most $C\,2^{m+1}(m+\log(2/\varepsilon^*)+1)^k\log(2/\delta)/\varepsilon^*=\tilde O(2^{n-\mathrm{len}(x)}\log(1/\delta)/\varepsilon^*)$ copies, and its classical part (reading the amplitudes of $|\hat\psi_{x0}\rangle,|\hat\psi_{x1}\rangle$ and the outcomes) runs within the same bound.
--
--   Differences from the source:
--   - generalization: the node $|\psi_x\rangle$ of the tree of an $n$-qubit $|\psi\rangle$, weights $p_{xb}/p_x$ and children $|\psi_{xb}\rangle$ → any unit $(m+1)$-qubit vector $\psi$ with its branch weights $w_b$ and normalized branches; reason: every $|\psi_x\rangle$ is such a vector with $w_b=p_{xb}/p_x$ and branches $|\psi_{xb}\rangle$ up to a phase, and $d_F$ is phase-invariant; conversely every unit vector is the root of its own tree
--   - generalization: $\varepsilon_x=\varepsilon/(2^{\ell}p_x)$, $\varepsilon_{xb}=\varepsilon/(2^{\ell+1}p_{xb})$ → any $\varepsilon_x>0$ and $\varepsilon_{xb}=\varepsilon_x/(2w_b)$; reason: the tree values satisfy this identity, and every positive $\varepsilon_x$ occurs for some $\varepsilon,\ell,p_x$
--   - generalization: “an adaptive algorithm … consumes copies of $|\psi_x\rangle$” → its quantum access is a nonadaptive list of Pauli observables drawn from $(m,\varepsilon^*,\delta)$ before measuring; the adaptivity is classical; reason: the proof’s adaptivity is in which $(\theta,\gamma)$ to evaluate, each evaluation a fresh Theorem 16 scheme; Algorithm 1 line 5 relies on this; such an algorithm is in particular an adaptive algorithm consuming copies
--   - reading: $\tilde O(2^{n-\mathrm{len}(x)}\log(1/\delta)/\varepsilon^*)$ copies and matching running time → $\le C2^{m+1}(m+\log(2/\varepsilon^*)+1)^k\log(2/\delta)/\varepsilon^*$ for copies, chooser time and post-processing time; $\varepsilon^*\in(0,1]$, $\delta\in(0,1)$; reason: Find-Coeffs is called only at $\varepsilon^\prime\in E\subseteq(0,1]$; $\log(1/\delta)$ read as $\log(2/\delta)$
--   - encoding: children with $p_{xb}=0$ ($\varepsilon_{xb}=\infty$) → no hypothesis on such a child; estimates are unit vectors; reason: the hypothesis is vacuous there
--   - encoding: Find-Coeffs$(|\hat\psi_{x0}\rangle,|\hat\psi_{x1}\rangle,|\psi_x\rangle,\varepsilon^*)$ with $\delta$ implicit → chooser input $[m,\varepsilon^*,\delta]$; post-processor side input: the amplitude lists of the two estimates; output cells $\operatorname{Re}\hat\alpha_{x0},\operatorname{Im}\hat\alpha_{x0},\operatorname{Re}\hat\alpha_{x1},\operatorname{Im}\hat\alpha_{x1}$; reason: fixed I/O layout of the RAM
--   - encoding: time and space with no cost model fixed → executed instructions and written cells of the published randomized real RAM `MatMulTimeLP`, worst case over the tape; reason: the paper fixes no model; this unit-cost real RAM with a uniform draw per step is the standard one for these bounds (declared in the module `basisSchemeSuccess`/`runFrom`)
--   - encoding: “with probability at least …” → a lower bound on the lower Lebesgue integral over both tapes of the outcome-weighted indicator; reason: no measurability hypothesis is needed and the bound implies the probability bound
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 5, p. 8 (proof pp. 8–11)

import Mathlib
import Definitions.hex_19.hex_d2.Def_PauliPureTomo_basisSchemeSuccess
import Definitions.hex_73.hex_15.Def_PauliPureTomo_condState

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing MatMulTimeLP

/-- Lemma 5 (Find-Coeffs), arXiv:2601.04444v2, p. 8, for an arbitrary `(m+1)`-qubit unit vector
`ψ = |ψ_x⟩` (so `n − len(x) = m + 1`), any `ε_x > 0`, and `ε_{xb} = ε_x/(2 w_b)` (`w_b` the
branch weight `p_{xb}/p_x`). The algorithm is a chooser program (input `[m, ε*, δ]`) drawing Pauli
observables measured on fresh copies of `|ψ_x⟩`, and a post-processor reading the amplitudes
of `|ψ̂_{x0}⟩, |ψ̂_{x1}⟩` and the outcomes, writing `Re α̂₀, Im α̂₀, Re α̂₁, Im α̂₁`. Copies and
time are `Õ(2^{m+1} log(1/δ)/ε*)`, read as `C 2^{m+1} (m + log(2/ε*) + 1)^k log(2/δ)/ε*`. -/
theorem lemma_5 :
    ∃ (Ch Q : Program) (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (m : ℕ) (εs δ : ℝ), 0 < εs → εs ≤ 1 → 0 < δ → δ < 1 →
        ∃ T₁ T₂ : ℕ,
          (T₁ : ℝ) ≤ C * 2 ^ (m + 1) * ((m : ℝ) + Real.log (2 / εs) + 1) ^ k *
            Real.log (2 / δ) / εs ∧
          (T₂ : ℝ) ≤ C * 2 ^ (m + 1) * ((m : ℝ) + Real.log (2 / εs) + 1) ^ k *
            Real.log (2 / δ) / εs ∧
          RunsWithin Ch [(m : ℝ), εs, δ] T₁ ∧
          (∀ ω : Tape, (chosenCount Ch [(m : ℝ), εs, δ] T₁ ω : ℝ) ≤
            C * 2 ^ (m + 1) * ((m : ℝ) + Real.log (2 / εs) + 1) ^ k * Real.log (2 / δ) / εs) ∧
          ∀ φ₀ φ₁ : Vec m, IsUnitVec φ₀ → IsUnitVec φ₁ →
            ObsPostRunsWithin (m + 1) Ch Q [(m : ℝ), εs, δ] (ampList φ₀ ++ ampList φ₁) T₁ T₂ ∧
            ∀ (ψ : Vec (m + 1)) (εx : ℝ), IsUnitVec ψ → 0 < εx → εs ≤ 0.1 * εx →
              (∀ b : Bool, 0 < branchWeight ψ b →
                dF (if b then φ₁ else φ₀) (branchState ψ b) ≤
                  ((m : ℝ) + 1) * Real.sqrt (εx / (2 * branchWeight ψ b))) →
              ENNReal.ofReal (1 - δ) ≤
                obsSchemeSuccess (m + 1) Ch Q [(m : ℝ), εs, δ] (ampList φ₀ ++ ampList φ₁) T₁ T₂
                  (proj ψ) (fun out =>
                    Complex.normSq ⟨out 0, out 1⟩ + Complex.normSq ⟨out 2, out 3⟩ = 1 ∧
                    dF (glue ⟨out 0, out 1⟩ ⟨out 2, out 3⟩ φ₀ φ₁) ψ ≤
                      ((m : ℝ) + 2) * Real.sqrt εx) := by sorry

end PauliPureTomo
