-- Prove2me | Theorems.hex_7a.hex_9e.Thm_ThreeSumFuture_light_positive_moment_overflow
-- name    : ThreeSumFuture.light_positive_moment_overflow
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:13:17.199709+00:00
-- url     : https://prove2.me/theorems/7a9e7719-2e92-57c1-adb4-6a84f5939bf9
-- title:
--   A finite read-only Light program flags oversized 3SUM groups from their moments
-- statement:
--   For each fixed support cap H, there is a deterministic one-entry Light program whose instruction bound depends only on H. Given the 2H+1 consecutive exact moments of a positive integer measure with distinct integer modes, it returns one exactly when there are more than H modes. It preserves the entire memory. The bound on intermediate word values is polynomial in the input moment bound, with coefficient and degree depending only on H. The moment array is supplied to the routine.
-- source:
--   New physical overflow test using the compiled leading Hankel arithmetic circuit of the inherited 3SUM construction and the positive-support threshold theorem. The fixed arithmetic and moment routines are from c0ldzy17's construction as included in Jionghan Wang's weighted solver. https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/ThreeSum/LightMomentDeterminant.lean

import Definitions.hex_c0.hex_46.Def_Submission_ThreeSum_LightMomentZeroDetector
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_37.hex_65.Thm_Light_Ends_iteLast
import Theorems.hex_b6.hex_8e.Thm_Light_Ends_set
import Theorems.hex_ca.hex_24.Thm_ThreeSum_LightMomentZeroDetector_atoms_moment
import Theorems.hex_cd.hex_54.Thm_ThreeSum_LightMomentZeroDetector_atoms_abs
import Theorems.hex_2e.hex_a2.Thm_ThreeSum_LightMomentZeroDetector_atoms_safe
import Theorems.hex_85.hex_2d.Thm_ThreeSum_LightFixedArithmetic_Circuit_compile_safe
import Theorems.hex_71.hex_27.Thm_ThreeSum_LightFixedArithmetic_Circuit_compile_val
import Theorems.hex_82.hex_33.Thm_ThreeSum_LightFixedArithmetic_Circuit_coefficient_pos
import Theorems.hex_71.hex_be.Thm_ThreeSum_LightFixedArithmetic_Circuit_bound_polynomial
import Theorems.hex_20.hex_88.Thm_ThreeSum_LightMomentDeterminant_eval_leading
import Theorems.hex_f3.hex_d0.Thm_ThreeSumFuture_hankel_support_threshold

open ThreeSum Light LightFixedArithmetic LightMomentDeterminant
open scoped BigOperators

set_option maxHeartbeats 300000

theorem ThreeSumFuture.light_positive_moment_overflow (H : ℕ) :
    ∃ (prog : Program) (steps degree : ℕ) (coeff : ℤ), 1 ≤ coeff ∧
      ∀ (A : Finset ℤ) (w : ℤ → ℤ), (∀ s ∈ A, 0 < w s) →
      ∀ (base depth : ℕ) (mem : ℕ → ℤ) (lim : Limits) (U : ℤ), 0 ≤ U →
      base + (2*H+1) ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
      max 1 (coeff*(U+1)^degree) ≤ lim.word →
      (∀ k ≤ 2*H, |mem (base+k)| ≤ U) →
      (∀ k ≤ 2*H, mem (base+k) = ∑ s ∈ A, w s * s^k) →
      Meets lim prog 0 depth [base, 0] mem steps
        (fun r out => r = (if H < A.card then 1 else 0 : ℤ) ∧ out = mem) := by sorry
