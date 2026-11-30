-- Prove2me | Theorems.hex_a9.hex_ab.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_zero
-- name    : PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:15:23.703304+00:00
-- url     : https://prove2.me/theorems/a9ab3c51-ad5b-48d1-adf9-fc2d30b7eff8
-- title:
--   Padic Gain Bound: coeffs In zero
-- statement:
--   The Padic Gain Bound construction uses the coeffs In zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L16-L16

import Definitions.hex_83.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_Struct
import Definitions.hex_0c.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_SubstitutionBound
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
variable {σ τ Kc : Type} [Field Kc] (Oc : Subring Kc)

theorem PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_zero : IntP Oc (0 : MvPolynomial τ Kc) := by sorry
