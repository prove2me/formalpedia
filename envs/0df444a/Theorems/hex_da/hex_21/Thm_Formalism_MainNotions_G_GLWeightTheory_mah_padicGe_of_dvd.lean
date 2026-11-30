-- Prove2me | Theorems.hex_da.hex_21.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_padicGe_of_dvd
-- name    : Formalism.MainNotions.G.GLWeightTheory.mah_padicGe_of_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:40:52.507461+00:00
-- url     : https://prove2.me/theorems/da21b394-7eb0-5a65-b330-517deb592545
-- title:
--   GLWeight Theory: mah padic Ge of dvd
-- statement:
--   The GLWeight Theory construction uses the mah padic Ge of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L268-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MahPadicGeOfDvd.lean#L268-L277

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

theorem Formalism.MainNotions.G.GLWeightTheory.mah_padicGe_of_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} {l : ℕ} (h : (p : ℤ) ^ l ∣ a) :
    PadicGe p (a : ℚ) l := by sorry
