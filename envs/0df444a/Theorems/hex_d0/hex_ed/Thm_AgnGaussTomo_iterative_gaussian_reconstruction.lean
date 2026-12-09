-- Prove2me | Theorems.hex_d0.hex_ed.Thm_AgnGaussTomo_iterative_gaussian_reconstruction
-- name    : AgnGaussTomo.iterative_gaussian_reconstruction
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:32:17.55298+00:00
-- url     : https://prove2.me/theorems/d0ed4495-1aff-5a45-b88f-bb87ba57dff9
-- title:
--   End-to-end robust mixed Gaussian tomography with explicit calibration and reconstruction budgets
-- statement:
--   Given n≥1 modes, a squeezing bound κ, a confidence δ, and a trace-distance contamination tolerance t≤1/20000, there is a Gaussian-measurement scheme that returns a physical Gaussian state. If the unknown state is within t of a Gaussian with inverse covariance norm at most κ, the output is within 60000 n t of the unknown state with probability at least 1−δ. The scheme calibrates in K≤5 LL(κ) batches then decodes one fresh batch. The separate sample bounds in the statement display the logarithmic cost in K from allocating failure probability across calibration stages.
-- source:
--   Auxiliary end-to-end bound for Theorem 3.4 of Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810. Uses the previously proved robust_iterative_seed_calibration and calibrated_gaussian_reconstruction. The explicit calibration budget carries an additional log(K+1).

import Mathlib
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Definitions.hex_fa.hex_94.Def_AgnGaussTomo_IsGaussianPOVM
import Definitions.hex_8e.hex_cb.Def_AgnGaussTomo_LL
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
open MeasureTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open scoped ENNReal

namespace AgnGaussTomo
theorem iterative_gaussian_reconstruction (n : ℕ) (hn : 1 ≤ n) (κ δ t : ℝ)
    (hκ : 1 ≤ κ) (hδ : 0 < δ) (hδ' : δ < 1) (ht : 0 < t) (ht' : t ≤ 1/20000) :
    ∃ (K B M : ℕ) (S : AdaptiveScheme n (B*K+M) ((Fin n ⊕ Fin n → ℝ) × ℝ))
      (est : (Fin (B*K+M) → (Fin n ⊕ Fin n → ℝ) × ℝ) → State (Occupation (Fin n))),
      (K:ℝ) ≤ 5 * LL κ ∧
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+((K:ℝ)+1)/(δ/2)+20000)*20000^2 ∧
      (M:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/(δ/2)+1/t)/t^2 ∧
      AgnGaussTomo.IsGaussianScheme S ∧ (∀ x, est x ∈ OptGaussTomo.boseGauss n) ∧
      ∀ (ρ π : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
        (V : OscillatorCovariance (Fin n)), GaussianAt π.coefficients m V → opNorm V⁻¹ ≤ κ →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal t →
        Succeeds S ρ.coefficients (fun x => traceDist ρ.coefficients (est x).coefficients ≤
          ENNReal.ofReal (60000*(n:ℝ)*t)) δ := by sorry
end AgnGaussTomo
