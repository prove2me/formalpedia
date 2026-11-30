-- Prove2me | Theorems.hex_82.hex_7d.Thm_PI_OkpW_dvd_pow_q_sub
-- name    : PI.OkpW.dvd_pow_q_sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:35:13.790276+00:00
-- url     : https://prove2.me/theorems/827df7eb-6721-48fa-a4eb-5d0382e38abe
-- title:
--   Okp W: dvd pow q sub
-- statement:
--   The Okp W construction uses the dvd pow q sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InertPrimeTeichmuller/DvdPowQSub.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InertPrimeTeichmuller/DvdPowQSub.lean#L55-L59

import Mathlib
import Definitions.hex_f5.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_CFrob
import Definitions.hex_37.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_DvdPowQSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
noncomputable section
open PI PI.OkpW
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]

theorem PI.OkpW.dvd_pow_q_sub (a b : 𝓞 K) (h : (p : 𝓞 K) ∣ a - b) (k : ℕ) :
    (p : 𝓞 K) ^ (k + 1) ∣ a ^ ((p ^ 2) ^ k) - b ^ ((p ^ 2) ^ k) := by sorry
