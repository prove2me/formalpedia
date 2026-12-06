-- Prove2me | Theorems.hex_91.hex_28.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_mul_aux_81abe5fd2144
-- name    : P2M_PositivityTheory_LocInh_GaloisCommutant__D_mul_aux_81abe5fd2144
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:24:56.441057+00:00
-- url     : https://prove2.me/theorems/912874d9-8bee-53bb-a9dc-80d969450425
-- title:
--   P2 M Positivity Theory Loc Inh Galois Commutant  D mul aux 81abe5fd2144: P2 M Positivity Theory Loc Inh Galois Commutant  D mul aux 81abe5fd2144
-- statement:
--   The P2 M Positivity Theory Loc Inh Galois Commutant  D mul aux 81abe5fd2144 construction uses the P2 M Positivity Theory Loc Inh Galois Commutant  D mul aux 81abe5fd2144 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L55-L57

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

theorem P2M_PositivityTheory_LocInh_GaloisCommutant__D_mul_aux_81abe5fd2144 (g h : GQ l) (b : Per6.BdR l) :
    Per6.σD (g * h) b = Per6.σD g (Per6.σD h b) := by sorry

alias «PositivityTheory».«LocInh».«GaloisCommutant».«σD_mul_aux» := P2M_PositivityTheory_LocInh_GaloisCommutant__D_mul_aux_81abe5fd2144
