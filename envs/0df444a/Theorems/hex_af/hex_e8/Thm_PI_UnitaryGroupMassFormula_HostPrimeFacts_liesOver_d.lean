-- Prove2me | Theorems.hex_af.hex_e8.Thm_PI_UnitaryGroupMassFormula_HostPrimeFacts_liesOver_d
-- name    : PI.UnitaryGroupMassFormula.HostPrimeFacts.liesOver_d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:31.967526+00:00
-- url     : https://prove2.me/theorems/afe8243d-c99c-458d-b2f8-52152b275028
-- title:
--   Host Prime Facts: lies Over d
-- statement:
--   The Host Prime Facts construction uses the lies Over d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HostPrimeSplitting/DSplit.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HostPrimeSplitting/DSplit.lean#L25-L34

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

theorem PI.UnitaryGroupMassFormula.HostPrimeFacts.liesOver_d (P : HeightOneSpectrum (𝓞 H.E)) (hP : ((H.d : ℤ) : 𝓞 H.E) ∈ P.asIdeal) :
    P.asIdeal.LiesOver (span {((H.d : ℕ) : ℤ)}) := by sorry
