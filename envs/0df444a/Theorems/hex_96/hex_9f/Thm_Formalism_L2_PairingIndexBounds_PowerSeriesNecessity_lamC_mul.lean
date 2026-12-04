-- Prove2me | Theorems.hex_96.hex_9f.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_lamC_mul
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.lamC_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:26:43.08385+00:00
-- url     : https://prove2.me/theorems/969fe933-98a6-5ed2-b487-bb2a0b742954
-- title:
--   Power Series Necessity: lam C mul
-- statement:
--   The Power Series Necessity construction uses the lam C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/IteratedFDerivConstSmul.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/IteratedFDerivConstSmul.lean#L32-L44

import Definitions.hex_d1.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_KerTh
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_7c.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_IteratedFDerivConstSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.lamC_mul {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) {s : ℂ} (hs : s ∈ TaylorLogMetric.Qbar) (hs0 : s ≠ 0) (t : ℂ) :
    TaylorLogMetric.lamC lam (s * t) = TaylorLogMetric.lamC lam s * TaylorLogMetric.lamC lam t := by sorry
