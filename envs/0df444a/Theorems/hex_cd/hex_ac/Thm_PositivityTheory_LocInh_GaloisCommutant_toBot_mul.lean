-- Prove2me | Theorems.hex_cd.hex_ac.Thm_PositivityTheory_LocInh_GaloisCommutant_toBot_mul
-- name    : PositivityTheory.LocInh.GaloisCommutant.toBot_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:24:53.354959+00:00
-- url     : https://prove2.me/theorems/cdac9912-89ae-5d60-b8de-f4034947ac50
-- title:
--   Galois Commutant: to Bot mul
-- statement:
--   The Galois Commutant construction uses the to Bot mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L30-L31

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

theorem PositivityTheory.LocInh.GaloisCommutant.toBot_mul (g h : GQ l) : Per6.toBot (g * h) = Per6.toBot g * Per6.toBot h := by sorry
