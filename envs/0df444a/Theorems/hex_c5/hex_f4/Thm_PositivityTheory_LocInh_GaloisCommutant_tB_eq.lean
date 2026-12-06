-- Prove2me | Theorems.hex_c5.hex_f4.Thm_PositivityTheory_LocInh_GaloisCommutant_tB_eq
-- name    : PositivityTheory.LocInh.GaloisCommutant.tB_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:24:52.383476+00:00
-- url     : https://prove2.me/theorems/c5f4d8c1-96fb-5628-b514-3f4311b74529
-- title:
--   Galois Commutant: t B eq
-- statement:
--   The Galois Commutant construction uses the t B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L77-L77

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
open PositivityTheory.LocInh.GaloisCommutant
variable {l : ℕ} [Fact l.Prime]

theorem PositivityTheory.LocInh.GaloisCommutant.tB_eq : tB l = Per6.cB l (Per6.tA l) := by sorry
