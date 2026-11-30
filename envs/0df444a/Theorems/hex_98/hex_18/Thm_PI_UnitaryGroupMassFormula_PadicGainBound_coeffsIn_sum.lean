-- Prove2me | Theorems.hex_98.hex_18.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_coeffsIn_sum
-- name    : PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:57:25.608552+00:00
-- url     : https://prove2.me/theorems/9818df59-6b48-5c91-b54e-51339df49f66
-- title:
--   Padic Gain Bound: coeffs In sum
-- statement:
--   The Padic Gain Bound construction uses the coeffs In sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L32-L34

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

theorem PI.UnitaryGroupMassFormula.PadicGainBound.coeffsIn_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial τ Kc) (h : ∀ i ∈ s, IntP Oc (f i)) :
    IntP Oc (∑ i ∈ s, f i) := by sorry
