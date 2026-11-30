-- Prove2me | Theorems.hex_d2.hex_9b.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_decLe_mono
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_decLe_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:42:20.942946+00:00
-- url     : https://prove2.me/theorems/d29b46d7-3ca7-44de-994a-27df6e94f13f
-- title:
--   GLWeight Theory: mah dec Le mono
-- statement:
--   The GLWeight Theory construction uses the mah dec Le mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L87-L88

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.mah_decLe_mono {p : ℕ} {θ s : ℝ} {K K' : ℕ} {f : ℕ → ℚ} (h : DecLe p θ s K f) (hK : K' ≤ K) :
    DecLe p θ s K' f := by sorry
