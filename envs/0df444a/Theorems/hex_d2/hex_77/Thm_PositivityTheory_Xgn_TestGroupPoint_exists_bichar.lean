-- Prove2me | Theorems.hex_d2.hex_77.Thm_PositivityTheory_Xgn_TestGroupPoint_exists_bichar
-- name    : PositivityTheory.Xgn.TestGroupPoint.exists_bichar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:29:34.666167+00:00
-- url     : https://prove2.me/theorems/d277b60a-873b-511e-a897-7b52cdddcd9c
-- title:
--   Test Group Point: exists bichar
-- statement:
--   The Test Group Point construction uses the exists bichar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValAtSpecMap.lean#L411-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValAtSpecMap.lean#L411-L459

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint

theorem PositivityTheory.Xgn.TestGroupPoint.exists_bichar {E : Type} [Field E] [NumberField E] (N p n : ℕ) [NeZero n] (hn : p ∣ n) {U : Type} [CommGroup U]
    (ζ : U) (hζ : ζ ^ p = 1) (e : (Fin N → 𝓞 E) →+ (Fin N → 𝓞 E) →+ ZMod n) :
    ∃ β : TorsT E N p →* TorsT E N p →* U, ∀ x x', β (qmk p x) (qmk p x') = ζ ^ (e x x').val := by sorry
