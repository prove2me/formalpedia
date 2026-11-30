-- Prove2me | Theorems.hex_59.hex_f4.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_PDiv_mono
-- name    : PI.UnitaryGroupMassFormula.PadicGainBound.PDiv.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:53:10.842117+00:00
-- url     : https://prove2.me/theorems/59f40eb6-dbd5-4650-9877-5cf4f4a42871
-- title:
--   PDiv: mono
-- statement:
--   The PDiv construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/FactorialPadicDivisibility.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/FactorialPadicDivisibility.lean#L12-L14

import Definitions.hex_27.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_Development
import Definitions.hex_4f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_FactorialPadicDivisibility
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.KernelEntryData Finset
open Formalism.MainNotions.G hiding al g0 gam lg rho
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PadicGainBound

theorem PI.UnitaryGroupMassFormula.PadicGainBound.PDiv.mono {p n : ℕ} {r r' : ℝ} (h : PDiv p n r) (hr : r' ≤ r) : PDiv p n r' := by sorry
