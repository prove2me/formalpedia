-- Prove2me | Theorems.hex_9a.hex_4c.Thm_UpperTheory_curve_cohomology_killed_by_finite_cover_pl_res_sq
-- name    : UpperTheory.curve_cohomology_killed_by_finite_cover.pl_res_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:42:40.684784+00:00
-- url     : https://prove2.me/theorems/9a4ca4e7-b5b9-5dc1-a124-53c9bda97356
-- title:
--   curve cohomology killed by finite cover: pl res sq
-- statement:
--   The curve cohomology killed by finite cover construction uses the pl res sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/CurveCohomologyKilledByFiniteCover.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/CurveCohomologyKilledByFiniteCover.lean#L106-L109

import Mathlib
import Definitions.hex_59.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafKillCut
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsMayerVietorisPreimageOfRestrictionsVanish
import Definitions.hex_b0.hex_69.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteExtPullbackIntegralClosureEqZero
import Definitions.hex_ea.hex_e9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteSurjectiveCurveCoverOfFunctionFieldE
import Definitions.hex_c0.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CurveCohomologyKilledByFiniteCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.curve_cohomology_killed_by_finite_cover

theorem UpperTheory.curve_cohomology_killed_by_finite_cover.pl_res_sq (q : ℕ) (i m : ℤ) {T S : Scheme.{0}} (f : T ⟶ S) {A B : S.Opens} (h : A ≤ B) (h' : f ⁻¹ᵁ A ≤ f ⁻¹ᵁ B)
    (x : Ht q (sch.obj B.toScheme) m i) :
    pl q i (T.homOfLE h') m (pl q i (f ∣_ B) m x) = pl q i (f ∣_ A) m (pl q i (S.homOfLE h) m x) := by sorry
