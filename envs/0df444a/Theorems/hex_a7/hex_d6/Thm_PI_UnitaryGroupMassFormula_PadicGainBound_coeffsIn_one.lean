-- Prove2me | Theorems.hex_a7.hex_d6.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_one
-- name    : PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:25.21708+00:00
-- url     : https://prove2.me/theorems/a7d6d998-66e4-5c78-8224-92f6b5562ff1
-- title:
--   Padic Gain Bound: coeffs In one
-- statement:
--   The Padic Gain Bound construction uses the coeffs In one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L18-L22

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

theorem PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_one : IntP Oc (1 : MvPolynomial τ Kc) := by sorry
