-- Prove2me | Theorems.hex_ca.hex_dc.Thm_LindbladStructLearn_Gibbs_gibbs_bounds
-- name    : LindbladStructLearn.Gibbs.gibbs_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:42:08.026777+00:00
-- url     : https://prove2.me/theorems/cadcd35e-d3e2-5eb5-b0ff-75c21c0ff497
-- title:
--   Zero-freeness and boundedness of Gibbs expectations at small coupling
-- statement:
--   Let $P\neq I$ be a Pauli, $Q_i$ ($i\in S$) Paulis with complex couplings $|z_i|\le\rho$, and suppose every vertex of the overlap graph on $\{P\}\cup\{Q_i\}$ has degree at most $\Delta$. If $(e^\rho-1)e^2(\Delta+2)\le1$, then the partition function $Z=\overline{\mathrm{tr}}\,e^{\sum_iz_iQ_i}$ is nonzero and
--   $$\left|\frac{\overline{\mathrm{tr}}(\sigma_Pe^{\sum_iz_iQ_i})}{\overline{\mathrm{tr}}(e^{\sum_iz_iQ_i})}\right|\le e^4(\Delta+1)(e^\rho-1).$$
--   This replaces the coefficient bounds of the cluster expansion of [HKT24] used in the proof of Lemma 5.19.
--
--   **Formalization Note** This is an auxiliary lemma in the machine-level verification of the learner `prog18 k` of Supplement Theorem 5.18, defined in `Definitions.Def_LindbladStructLearn_Learner18` (which builds on `Learner13` and `Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`; `DetRun P m s u` means that program `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.18 and its proof (Section 5.5, Lemma 5.19, eqs. (5.190)–(5.199)), Algorithm 5 (p.46), Theorem 5.11: machine-level verification of the Gibbs-state learner

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
theorem gibbs_bounds {n : ℕ} {ι : Type*} [DecidableEq ι] (P : Pauli n) (hP : P ≠ 0) (Q : ι → Pauli n) (z : ι → ℂ) (S : Finset ι)
    (Δ : ℕ)
    (hdeg : ∀ o ∈ insert none (S.map Function.Embedding.some),
      (((insert none (S.map Function.Embedding.some)).filter (ovl (Qo P Q) o)).erase o).card ≤ Δ)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hz : ∀ i ∈ S, ‖z i‖ ≤ ρ)
    (hρ : (Real.exp ρ - 1) * Real.exp 2 * ((Δ : ℝ) + 2) ≤ 1) :
    Zf Q z 1 S ≠ 0 ∧
      ‖Zf Q z (pauliMatrix P) S / Zf Q z 1 S‖ ≤ Real.exp 4 * ((Δ : ℝ) + 1) * (Real.exp ρ - 1) := by sorry
end LindbladStructLearn.Gibbs
