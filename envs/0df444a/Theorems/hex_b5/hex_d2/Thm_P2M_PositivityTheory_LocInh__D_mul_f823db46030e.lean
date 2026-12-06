-- Prove2me | Theorems.hex_b5.hex_d2.Thm_P2M_PositivityTheory_LocInh__D_mul_f823db46030e
-- name    : P2M_PositivityTheory_LocInh__D_mul_f823db46030e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:25:16.785225+00:00
-- url     : https://prove2.me/theorems/b5d2423f-7fc0-59f6-916d-f9a1004c58c9
-- title:
--   P2 M Positivity Theory Loc Inh  D mul f823db46030e: P2 M Positivity Theory Loc Inh  D mul f823db46030e
-- statement:
--   The P2 M Positivity Theory Loc Inh  D mul f823db46030e construction uses the P2 M Positivity Theory Loc Inh  D mul f823db46030e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L95-L96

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

theorem P2M_PositivityTheory_LocInh__D_mul_f823db46030e (g h : GQ l) (b : Per6.BdR l) : Per6.σD (g * h) b = Per6.σD g (Per6.σD h b) := by sorry

alias «PositivityTheory».«LocInh».«σD_mul» := P2M_PositivityTheory_LocInh__D_mul_f823db46030e
