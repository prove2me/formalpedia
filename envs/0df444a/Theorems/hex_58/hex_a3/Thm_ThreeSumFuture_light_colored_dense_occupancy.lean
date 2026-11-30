-- Prove2me | Theorems.hex_58.hex_a3.Thm_ThreeSumFuture_light_colored_dense_occupancy
-- name    : ThreeSumFuture.light_colored_dense_occupancy
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T09:35:11.718814+00:00
-- url     : https://prove2.me/theorems/58a3d022-68b6-5b0c-8ab1-5e5317f960ee
-- title:
--   A five-argument Light program for all colored 3SUM targets on signed inputs of linear magnitude
-- statement:
--   For any caller and physical report procedure there is a fixed finite program preserving both reserved slots and the four-field store. On every original input of signed integers with absolute value at most its length n, and every admissible coloring, entry 3 reads the original array, prelude width and six coloring fields. It constructs the three color classes and physically returns the entire target array and its exact pair-sum membership bits. Repeated values and empty classes are allowed. The program preserves the caller's memory prefix, has polynomial resource needs and satisfies the benchmark PowerBound with exponent 8/5.
-- source:
--   Constructive special case of the open uniform colored 3SUM occupancy producer https://prove2.me/theorems/37eba3bc-5d40-51d7-ab0b-b67f7c509af4. The Light instruction semantics and existing verified color, histogram and Karatsuba routines are credited to the benchmark developers and the inherited Wang repository. The composition, signed gathering and budget are developed for this frontier.

import Definitions.hex_e7.hex_85.Def_Submission_ThreeSum_StageBounds
import Definitions.hex_c6.hex_03.Def_Submission_ThreeSum_LightArgumentTable
import Definitions.hex_23.hex_f1.Def_Submission_ThreeSum_ColorParameters
import Definitions.hex_13.hex_dd.Def_Submission_ThreeSum_LightHistogram
import Definitions.hex_9e.hex_f0.Def_Submission_ThreeSumApsp_Lang_Tasks
import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
import Definitions.hex_8a.hex_e0.Def_Submission_ThreeSumApsp_Lang_Rules
import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_94.hex_eb.Thm_ThreeSum_LightColorClasses_program_meets
import Theorems.hex_66.hex_60.Thm_ThreeSum_LightNatPower_program_meets
import Theorems.hex_8c.hex_0e.Thm_ThreeSum_LightHistogram_count_succ
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_f3.hex_64.Thm_ThreeSum_LightColorClasses_time_bound
import Theorems.hex_6a.hex_1a.Thm_ThreeSum_ColorClassLists_mem_classList
import Theorems.hex_c5.hex_4f.Thm_ThreeSum_ColorClassLists_mem_negClassList
import Theorems.hex_bf.hex_d6.Thm_ThreeSum_ColorClassLists_length_classList_le
import Theorems.hex_9c.hex_b1.Thm_ThreeSum_Coloring_mem_values
import Theorems.hex_d2.hex_4c.Thm_ThreeSum_Coloring_mem_negValues
import Theorems.hex_1a.hex_5f.Thm_ThreeSum_StageBounds_PowerBound_const
import Theorems.hex_49.hex_a0.Thm_Light_fill_meets
import Theorems.hex_76.hex_83.Thm_Light_Ends_forMem
import Theorems.hex_78.hex_84.Thm_Light_Ends_storeLast
import Theorems.hex_90.hex_15.Thm_Light_Ends_pieceLast
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_79.hex_26.Thm_Light_SameOutside_refl
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

open Light ThreeSum ThreeSum.StageBounds

theorem ThreeSumFuture.light_colored_dense_occupancy :
    ∀ wrapper report : Stmt, ∃ (P : Program) (need : ℕ → ℕ → Need) (time : ℕ → ℕ),
      PolyNeed need ∧ PowerBound time (8/5) ∧
      (∀ n U, 5+(U+1)^2≤(need n U).word ∧ 1+6*n≤(need n U).cells ∧ 2≤(need n U).depth) ∧
      P[0]?=some wrapper ∧ P[1]?=some report ∧ P[2]?=some (LightArgumentTable.stores 0 4) ∧
      ∀ {lim : Limits} {n : ℕ} (x : Fin n → ℤ) (p : Coloring.Parameter (n.log2+1)) (μ : ℕ → ℤ)
        (src params fields dst depth U : ℕ),
        Seg μ src (List.ofFn x) → μ params=(n.log2:ℤ) → Seg μ fields (ColorParameters.fields p) →
        (∀ i, |x i|≤(n:ℤ)) → src+n≤fields → params<fields → dst=fields+6 →
        (need n U).Ok lim dst depth →
        let xs := ColorClassLists.classList p x 0 1
        let ys := ColorClassLists.classList p x 1 1
        let zs := ColorClassLists.classList p x 2 (-1)
        Meets lim P 3 (depth+1) [src,n,params,fields,dst] μ (time n)
          (fun m out => m=(zs.length:ℤ) ∧ Kept μ out fields ∧ ∀ j : Fin zs.length,
            out (dst+1+4*n+j.val)=zs.get j ∧
            (out (dst+1+5*n+j.val)=0 ∨ out (dst+1+5*n+j.val)=1) ∧
            (out (dst+1+5*n+j.val)=1 ↔ ∃ a∈xs, ∃ b∈ys, a+b=zs.get j)) := by sorry
