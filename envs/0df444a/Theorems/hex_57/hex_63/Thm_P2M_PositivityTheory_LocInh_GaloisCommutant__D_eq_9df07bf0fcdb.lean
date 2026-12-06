-- Prove2me | Theorems.hex_57.hex_63.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_9df07bf0fcdb
-- name    : P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_9df07bf0fcdb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:25:12.690533+00:00
-- url     : https://prove2.me/theorems/57638104-65b0-5030-a95a-43051c7b1437
-- title:
--   P2 M Positivity Theory Loc Inh Galois Commutant  D eq 9df07bf0fcdb: P2 M Positivity Theory Loc Inh Galois Commutant  D eq 9df07bf0fcdb
-- statement:
--   The P2 M Positivity Theory Loc Inh Galois Commutant  D eq 9df07bf0fcdb construction uses the P2 M Positivity Theory Loc Inh Galois Commutant  D eq 9df07bf0fcdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L33-L33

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

theorem P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_9df07bf0fcdb (g : GQ l) : Per6.σD g = galBdRField (Per6.toBot g) := by sorry

alias «PositivityTheory».«LocInh».«GaloisCommutant».«σD_eq» := P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_9df07bf0fcdb
