-- Prove2me | Theorems.hex_72.hex_d9.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant_cD__A_3184835fd89b
-- name    : P2M_PositivityTheory_LocInh_GaloisCommutant_cD__A_3184835fd89b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:26:21.273079+00:00
-- url     : https://prove2.me/theorems/72d96e51-4b90-5ce1-9750-0be31cd3fa4c
-- title:
--   P2 M Positivity Theory Loc Inh Galois Commutant c D  A 3184835fd89b: P2 M Positivity Theory Loc Inh Galois Commutant c D  A 3184835fd89b
-- statement:
--   The P2 M Positivity Theory Loc Inh Galois Commutant c D  A 3184835fd89b construction uses the P2 M Positivity Theory Loc Inh Galois Commutant c D  A 3184835fd89b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L70-L72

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

theorem P2M_PositivityTheory_LocInh_GaloisCommutant_cD__A_3184835fd89b (g : GQ l) : cD l (Per6.χA (Per6.toBot g)) =
    oD l (algebraMap ℚ_[l] (Om l) ((χQ l g : ℚ_[l]ˣ) : ℚ_[l])) := by sorry

alias «PositivityTheory».«LocInh».«GaloisCommutant».«cD_χA» := P2M_PositivityTheory_LocInh_GaloisCommutant_cD__A_3184835fd89b
