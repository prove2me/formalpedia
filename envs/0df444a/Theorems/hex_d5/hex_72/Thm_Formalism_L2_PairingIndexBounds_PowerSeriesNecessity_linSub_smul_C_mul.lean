-- Prove2me | Theorems.hex_d5.hex_72.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_linSub_smul_C_mul
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.linSub_smul_C_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:32:03.93799+00:00
-- url     : https://prove2.me/theorems/d5725a1a-cbda-5fad-aefc-c611e712e40c
-- title:
--   Power Series Necessity: lin Sub smul C mul
-- statement:
--   The Power Series Necessity construction uses the lin Sub smul C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/IteratedFDerivConstSmul.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/IteratedFDerivConstSmul.lean#L69-L74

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

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.linSub_smul_C_mul {σ R : Type} [Fintype σ] [CommRing R] (B : σ → σ → R) (c t : R) (G : MvPowerSeries σ R) :
    Formalism.MainNotions.FormalGroupSystem.linSub B (c • (MvPowerSeries.C t * G)) = MvPowerSeries.C (c * t) * Formalism.MainNotions.FormalGroupSystem.linSub B G := by sorry
