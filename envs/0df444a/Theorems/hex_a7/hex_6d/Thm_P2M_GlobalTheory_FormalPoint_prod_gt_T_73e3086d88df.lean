-- Prove2me | Theorems.hex_a7.hex_6d.Thm_P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df
-- name    : P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:13:13.311925+00:00
-- url     : https://prove2.me/theorems/a76de5df-3163-42e2-a7ca-6e30088ead2f
-- title:
--   P2 M Global Theory Formal Point prod gt T 73e3086d88df: P2 M Global Theory Formal Point prod gt T 73e3086d88df
-- statement:
--   The P2 M Global Theory Formal Point prod gt T 73e3086d88df construction uses the P2 M Global Theory Formal Point prod gt T 73e3086d88df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueIsPointOfDualNumber.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueIsPointOfDualNumber.lean#L82-L89

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]

theorem P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df {T T' : Over (Spec (CommRingCat.of R))} (ρ : T' ⟶ T) (p : T ⟶ D.P.A) (χ : D.X)
    {U : Type} [CommGroup U] (h : (T'.left ⟶ D.P.A.left) → U) :
    ∏ k, h (ρ.left ≫ DegPre.gtφT D T p χ k) ^ DegPre.gtε k =
      (h (cP D T' χ * (ρ ≫ p)).left)⁻¹ * h (cP D T' χ).left * h (ρ ≫ p).left * (h (1 : T' ⟶ D.P.A).left)⁻¹ := by sorry

alias «GlobalTheory».«FormalPoint».«prod_gtφT» := P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df
