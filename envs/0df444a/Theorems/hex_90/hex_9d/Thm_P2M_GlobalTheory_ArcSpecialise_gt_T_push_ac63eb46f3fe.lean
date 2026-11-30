-- Prove2me | Theorems.hex_90.hex_9d.Thm_P2M_GlobalTheory_ArcSpecialise_gt_T_push_ac63eb46f3fe
-- name    : P2M_GlobalTheory_ArcSpecialise_gt_T_push_ac63eb46f3fe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:47:33.93051+00:00
-- url     : https://prove2.me/theorems/909d0e95-4cc0-48b5-9c51-4605bc3b535f
-- title:
--   P2 M Global Theory Arc Specialise gt T push ac63eb46f3fe: P2 M Global Theory Arc Specialise gt T push ac63eb46f3fe
-- statement:
--   The P2 M Global Theory Arc Specialise gt T push ac63eb46f3fe construction uses the P2 M Global Theory Arc Specialise gt T push ac63eb46f3fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsPullFOfGenRel.lean#L154-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsPullFOfGenRel.lean#L154-L168

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left}

theorem P2M_GlobalTheory_ArcSpecialise_gt_T_push_ac63eb46f3fe (gp : IsGrpPullback D'.P.A D.P.A (spMap f) Φ) {χ : D.X} {χ' : D'.X}
    (hc : (D'.c χ').left ≫ Φ = spMap f ≫ (D.c χ).left) {T : Over (Sp R)} {T' : Over (Sp R')} (h : T'.left ⟶ T.left)
    {b' : T' ⟶ D'.P.A} {b : T ⟶ D.P.A} (hb : b'.left ≫ Φ = h ≫ b.left) (i : Fin 4) :
    DegPre.gtφT D' T' b' χ' i ≫ Φ = h ≫ DegPre.gtφT D T b χ i := by sorry

alias «GlobalTheory».«ArcSpecialise».«gtφT_push» := P2M_GlobalTheory_ArcSpecialise_gt_T_push_ac63eb46f3fe
