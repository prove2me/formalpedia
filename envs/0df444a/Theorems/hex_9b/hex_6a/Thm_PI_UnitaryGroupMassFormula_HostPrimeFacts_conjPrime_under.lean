-- Prove2me | Theorems.hex_9b.hex_6a.Thm_PI_UnitaryGroupMassFormula_HostPrimeFacts_conjPrime_under
-- name    : PI.UnitaryGroupMassFormula.HostPrimeFacts.conjPrime_under
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:01.299494+00:00
-- url     : https://prove2.me/theorems/9b6a6d9d-1203-5e72-a114-04ac15ad5967
-- title:
--   Host Prime Facts: conj Prime under
-- statement:
--   The Host Prime Facts construction uses the conj Prime under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HostPrimeSplitting/DSplit.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HostPrimeSplitting/DSplit.lean#L54-L59

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_e5.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_DSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Ideal
open scoped Pointwise
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HostPrimeFacts
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R)

theorem PI.UnitaryGroupMassFormula.HostPrimeFacts.conjPrime_under (P : HeightOneSpectrum (𝓞 H.E)) :
    (conjPrime H P).under (𝓞 H.F) = P.under (𝓞 H.F) := by sorry
