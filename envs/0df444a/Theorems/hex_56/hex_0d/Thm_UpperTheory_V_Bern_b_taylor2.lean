-- Prove2me | Theorems.hex_56.hex_0d.Thm_UpperTheory_V_Bern_b_taylor2
-- name    : UpperTheory.V.Bern.b_taylor2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:17:37.287042+00:00
-- url     : https://prove2.me/theorems/560db405-6e51-500c-aecb-759b5a4a9c7d
-- title:
--   Bern: b taylor2
-- statement:
--   The Bern construction uses the b taylor2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/BernoulliNumbers/BTaylor2.lean#L37-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/BernoulliNumbers/BTaylor2.lean#L37-L79

import Mathlib
import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_84.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BTaylor2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern

theorem UpperTheory.V.Bern.b_taylor2 :
    ∀ (s : ℂ) (a u v : ℝ), 0 < a → a ≤ u → a ≤ v → -2 ≤ s.re → ‖(v : ℂ) ^ (-s) - (u : ℂ) ^ (-s) + s * ((v : ℂ) - u) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2) * (v - u) ^ 2 := by sorry
