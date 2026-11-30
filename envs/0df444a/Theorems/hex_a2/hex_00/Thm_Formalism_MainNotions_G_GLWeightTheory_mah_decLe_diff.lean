-- Prove2me | Theorems.hex_a2.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_decLe_diff
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_decLe_diff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:38.925133+00:00
-- url     : https://prove2.me/theorems/a200a8d3-c422-5ce8-95d6-c7fafc23b4a4
-- title:
--   GLWeight Theory: mah dec Le diff
-- statement:
--   The GLWeight Theory construction uses the mah dec Le diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L90-L96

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_decLe_diff {p : ℕ} {θ s : ℝ} {K : ℕ} {f : ℕ → ℚ} (h : DecLe p θ s (K + 1) f) :
    DecLe p θ (s + θ) K (fwdDiff 1 f) := by sorry
