-- Prove2me | Theorems.hex_9f.hex_42.Thm_P2M_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_mul__fb114941055d
-- name    : P2M_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_mul__fb114941055d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:52.40313+00:00
-- url     : https://prove2.me/theorems/9f42cc94-9f51-51a8-9764-2f6e3b4a349b
-- title:
--   P2 M PI Unitary Group Mass Formula Padic Gain Bound coeffs In mul  fb114941055d: P2 M PI Unitary Group Mass Formula Padic Gain Bound coeffs In mul  fb114941055d
-- statement:
--   The P2 M PI Unitary Group Mass Formula Padic Gain Bound coeffs In mul  fb114941055d construction uses the P2 M PI Unitary Group Mass Formula Padic Gain Bound coeffs In mul  fb114941055d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L27-L30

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

theorem P2M_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_mul__fb114941055d {x y : MvPolynomial τ Kc} (hx : IntP Oc x) (hy : IntP Oc y) : IntP Oc (x * y) := by sorry

alias «PI».«UnitaryGroupMassFormula».«PadicGainBound».«coeffsIn_mul₂» := P2M_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_mul__fb114941055d
