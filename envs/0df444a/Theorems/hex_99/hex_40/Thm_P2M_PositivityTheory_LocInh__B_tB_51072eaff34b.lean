-- Prove2me | Theorems.hex_99.hex_40.Thm_P2M_PositivityTheory_LocInh__B_tB_51072eaff34b
-- name    : P2M_PositivityTheory_LocInh__B_tB_51072eaff34b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:25:34.245609+00:00
-- url     : https://prove2.me/theorems/994069a0-09b0-5c1e-9a5c-b01bb80fc6f8
-- title:
--   P2 M Positivity Theory Loc Inh  B t B 51072eaff34b: P2 M Positivity Theory Loc Inh  B t B 51072eaff34b
-- statement:
--   The P2 M Positivity Theory Loc Inh  B t B 51072eaff34b construction uses the P2 M Positivity Theory Loc Inh  B t B 51072eaff34b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L116-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L116-L117

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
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
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh__B_tB_51072eaff34b (g : GQ l) : Per6.σB g (tB l) = qB l ((χQ l g : ℚ_[l]ˣ) : ℚ_[l]) * tB l := by sorry

alias «PositivityTheory».«LocInh».«σB_tB» := P2M_PositivityTheory_LocInh__B_tB_51072eaff34b
