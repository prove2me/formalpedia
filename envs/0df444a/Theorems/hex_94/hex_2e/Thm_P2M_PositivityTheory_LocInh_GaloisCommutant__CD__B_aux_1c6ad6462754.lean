-- Prove2me | Theorems.hex_94.hex_2e.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__CD__B_aux_1c6ad6462754
-- name    : P2M_PositivityTheory_LocInh_GaloisCommutant__CD__B_aux_1c6ad6462754
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:26:18.889049+00:00
-- url     : https://prove2.me/theorems/942ef78b-7750-5b09-b48e-006508ae2e47
-- title:
--   P2 M Positivity Theory Loc Inh Galois Commutant  CD  B aux 1c6ad6462754: P2 M Positivity Theory Loc Inh Galois Commutant  CD  B aux 1c6ad6462754
-- statement:
--   The P2 M Positivity Theory Loc Inh Galois Commutant  CD  B aux 1c6ad6462754 construction uses the P2 M Positivity Theory Loc Inh Galois Commutant  CD  B aux 1c6ad6462754 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L47-L50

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

theorem P2M_PositivityTheory_LocInh_GaloisCommutant__CD__B_aux_1c6ad6462754 (g : GQ l) (b : Per6.Bcris l) : ιCD l (Per6.σB g b) = Per6.σD g (ιCD l b) := by sorry

alias «PositivityTheory».«LocInh».«GaloisCommutant».«ιCD_σB_aux» := P2M_PositivityTheory_LocInh_GaloisCommutant__CD__B_aux_1c6ad6462754
