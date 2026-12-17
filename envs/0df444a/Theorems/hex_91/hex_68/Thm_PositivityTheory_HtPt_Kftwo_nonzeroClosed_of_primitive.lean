-- Prove2me | Theorems.hex_91.hex_68.Thm_PositivityTheory_HtPt_Kftwo_nonzeroClosed_of_primitive
-- name    : PositivityTheory.HtPt.Kftwo.nonzeroClosed_of_primitive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:59:08.26064+00:00
-- url     : https://prove2.me/theorems/91688830-dfb0-5f33-b4a2-45c2b59da1e4
-- title:
--   Kftwo: nonzero Closed of primitive
-- statement:
--   The Kftwo construction uses the nonzero Closed of primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoFrame.lean#L159-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoFrame.lean#L159-L179

import Mathlib
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_bb.hex_1e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoFrame
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels GlobalTheory.KeyUnitModels GlobalTheory.KeyCancel IsLocalRing
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem PositivityTheory.HtPt.Kftwo.nonzeroClosed_of_primitive {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {G : Over (Sp V)}
    [Smooth G.hom] {L : LB G.left} (θ : L.Sec)
    (h : ∀ (d : V) (θ' : L.Sec), (∀ i, θ.f i = constFn G.hom _ d * θ'.f i) → IsUnit d) : NonzeroClosed (X := G) θ := by sorry
