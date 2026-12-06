-- Prove2me | Theorems.hex_5a.hex_95.Thm_PositivityTheory_LocInh_inv_exists_iotaB
-- name    : PositivityTheory.LocInh.inv_exists_iotaB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:00.671899+00:00
-- url     : https://prove2.me/theorems/5a956bb7-9a52-52c4-89e9-ccfc939f7bea
-- title:
--   Loc Inh: inv exists iota B
-- statement:
--   The Loc Inh construction uses the inv exists iota B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InvRestrictScalarsMem.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InvRestrictScalarsMem.lean#L122-L128

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1600000

theorem PositivityTheory.LocInh.inv_exists_iotaB {ε : PreTilt (normInteger ℂ_[l]) l} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l).symm ε) ≠ 1)
    {n : ℕ} {y : ACris.BCrisPlus ℂ_[l] l} {z : Per6.BdR l}
    (h : invPlusD l y = cD l (ACris.periodT hε) ^ n * z) :
    ∃ x : ACris.BCris hε, ACris.iotaB hε hζ x = z := by sorry
