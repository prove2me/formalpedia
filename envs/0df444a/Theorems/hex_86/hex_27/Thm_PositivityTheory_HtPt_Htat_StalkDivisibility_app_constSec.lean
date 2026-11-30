-- Prove2me | Theorems.hex_86.hex_27.Thm_PositivityTheory_HtPt_Htat_StalkDivisibility_app_constSec
-- name    : PositivityTheory.HtPt.Htat.StalkDivisibility.app_constSec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:48:11.314197+00:00
-- url     : https://prove2.me/theorems/8627dd97-50b0-4c13-aa7c-31b360176989
-- title:
--   Stalk Divisibility: app const Sec
-- statement:
--   The Stalk Divisibility construction uses the app const Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfReg.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfReg.lean#L82-L97

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_38.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompatStatement
import Definitions.hex_da.hex_98.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfReg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.StalkDivisibility
variable {B C R : Type} [CommRing B] [CommRing C] [CommRing R] {X Y : Scheme.{0}}

theorem PositivityTheory.HtPt.Htat.StalkDivisibility.app_constSec {R' : Type} [CommRing R'] (p : X ⟶ Spec (CommRingCat.of R)) (p' : Y ⟶ Spec (CommRingCat.of R'))
    (F : Y ⟶ X) (φ : R →+* R') (hF : F ≫ p = p' ≫ Spec.map (CommRingCat.ofHom φ)) (U : X.Opens) (d : R) :
    (F.app U).hom (constSec p U d) = constSec p' (F ⁻¹ᵁ U) (φ d) := by sorry
