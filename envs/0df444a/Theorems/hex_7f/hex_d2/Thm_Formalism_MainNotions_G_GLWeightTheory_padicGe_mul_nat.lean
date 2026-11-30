-- Prove2me | Theorems.hex_7f.hex_d2.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mul_nat
-- name    : Formalism.MainNotions.G.GLWeightTheory.padicGe_mul_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:32:54.889095+00:00
-- url     : https://prove2.me/theorems/7fd2d262-fbdb-5af0-8795-9bf547cd4b81
-- title:
--   GLWeight Theory: padic Ge mul nat
-- statement:
--   The GLWeight Theory construction uses the padic Ge mul nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PadicGeMulNat.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PadicGeMulNat.lean#L77-L80

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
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

theorem Formalism.MainNotions.G.GLWeightTheory.padicGe_mul_nat {p : ℕ} [Fact p.Prime] {x : ℚ} {r : ℝ} (hx : PadicGe p x r) (k : ℕ) :
    PadicGe p (x * (k : ℚ)) r := by sorry
