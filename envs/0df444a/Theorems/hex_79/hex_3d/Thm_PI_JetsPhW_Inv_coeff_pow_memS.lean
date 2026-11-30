-- Prove2me | Theorems.hex_79.hex_3d.Thm_PI_JetsPhW_Inv_coeff_pow_memS
-- name    : PI.JetsPhW.Inv.coeff_pow_memS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T08:13:12.333587+00:00
-- url     : https://prove2.me/theorems/793dcf11-959d-4fb8-929d-998700a23dd4
-- title:
--   Inv: coeff pow mem S
-- statement:
--   The Inv construction uses the coeff pow mem S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JetIntegrality/InvOmega.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JetIntegrality/InvOmega.lean#L25-L37

import Mathlib
import Definitions.hex_23.hex_f0.Def_Formalism_PeriodIntegrals_JetsPhW
import Definitions.hex_66.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InverseOmegaHolds
import Definitions.hex_39.hex_df.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerTer
import Definitions.hex_cf.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_InvOmega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.JetsPhW PI.JetsPhW.Inv
variable {p : ℕ} [Fact p.Prime]

theorem PI.JetsPhW.Inv.coeff_pow_memS {S : Subring ℂ_[p]} {f : PowerSeries ℂ_[p]} {m : ℕ}
    (hf : ∀ i ≤ m, PowerSeries.coeff i f ∈ S) (k : ℕ) : ∀ i ≤ m, PowerSeries.coeff i (f ^ k) ∈ S := by sorry
