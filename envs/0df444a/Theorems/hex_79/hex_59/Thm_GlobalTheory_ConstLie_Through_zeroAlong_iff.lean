-- Prove2me | Theorems.hex_79.hex_59.Thm_GlobalTheory_ConstLie_Through_zeroAlong_iff
-- name    : GlobalTheory.ConstLie.Through.zeroAlong_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:45:55.368813+00:00
-- url     : https://prove2.me/theorems/7959a866-b07e-5654-a69c-4535e7a5e83a
-- title:
--   Through: zero Along iff
-- statement:
--   The Through construction uses the zero Along iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueConstantTangentVectorsAlongArc.lean#L118-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueConstantTangentVectorsAlongArc.lean#L118-L156

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ConstLie
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory.ConstTan GlobalTheory.FormalPoint
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left} (w : LB.Iso D'.P.L (D.P.L.pull Φ)) (e : D.X → D'.X)
  {T : Over (Sp R)} {T' : Over (Sp R')} (h : T'.left ⟶ T.left)
variable {w e h}

theorem GlobalTheory.ConstLie.Through.zeroAlong_iff {f : Sp R' ⟶ Sp R} (gp : IsPullback Φ D'.P.A.hom D.P.A.hom f)
    (he : Function.Surjective e) {g₀ : GtPt D T} {g : GtPt D' T'} (H : Through w e h g₀ g)
    {S : Over (Sp R)} {S' : Over (Sp R')} (ρ : S ⟶ T) (ρ' : S' ⟶ T') (c : S'.left ⟶ S.left)
    (hc : ρ'.left ≫ h = c ≫ ρ.left) (σ : S.left ⟶ S'.left) (hσ : σ ≫ c = 𝟙 _) :
    ZeroAlong g₀ ρ ↔ ZeroAlong g ρ' := by sorry
