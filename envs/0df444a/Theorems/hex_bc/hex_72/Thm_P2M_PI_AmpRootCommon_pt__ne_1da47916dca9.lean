-- Prove2me | Theorems.hex_bc.hex_72.Thm_P2M_PI_AmpRootCommon_pt__ne_1da47916dca9
-- name    : P2M_PI_AmpRootCommon_pt__ne_1da47916dca9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:25:53.865136+00:00
-- url     : https://prove2.me/theorems/bc72d51a-666b-4773-8c1d-8f6f8aeebf1f
-- title:
--   P2 M PI Amp Root Common pt  ne 1da47916dca9: P2 M PI Amp Root Common pt  ne 1da47916dca9
-- statement:
--   The P2 M PI Amp Root Common pt  ne 1da47916dca9 construction uses the P2 M PI Amp Root Common pt  ne 1da47916dca9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/NegOnePowMulSelf.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/NegOnePowMulSelf.lean#L28-L30

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_a3.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_PtEntryNeZeroImp
import Definitions.hex_0c.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_SuperdiagPairingAdjacent
import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem P2M_PI_AmpRootCommon_pt__ne_1da47916dca9 (p : Point ℂ (r + 1)) (i : Fin (r + 1)) : ptζ p i ≠ 0 := by sorry

alias «PI».«AmpRootCommon».«ptζ_ne» := P2M_PI_AmpRootCommon_pt__ne_1da47916dca9
