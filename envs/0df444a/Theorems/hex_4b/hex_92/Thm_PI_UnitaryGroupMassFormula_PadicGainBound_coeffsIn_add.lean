-- Prove2me | Theorems.hex_4b.hex_92.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_add
-- name    : PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:33:07.250956+00:00
-- url     : https://prove2.me/theorems/4b920df4-0ea0-5f85-9001-d553ac9517a3
-- title:
--   Padic Gain Bound: coeffs In add
-- statement:
--   The Padic Gain Bound construction uses the coeffs In add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L24-L25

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

theorem PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_add {x y : MvPolynomial τ Kc} (hx : IntP Oc x) (hy : IntP Oc y) : IntP Oc (x + y) := by sorry
