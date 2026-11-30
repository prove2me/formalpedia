-- Prove2me | Theorems.hex_51.hex_3e.Thm_Formalism_WindowSums_windowSum_count
-- name    : Formalism.WindowSums.windowSum_count
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:57:28.704715+00:00
-- url     : https://prove2.me/theorems/513e0b1e-a41b-4b3b-92ca-c06a9762068d
-- title:
--   Window Sums: window Sum count
-- statement:
--   The Window Sums construction uses the window Sum count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/WindowSum.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/WindowSum.lean#L9-L40

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_fe.hex_8b.Def_Formalism_WindowSums_AnnihilatorPolynomials_WindowSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WindowSums
open Finset

theorem Formalism.WindowSums.windowSum_count (a : ℤ) (L : ℕ) (r : ℤ) (hr : 0 < r) :
    ((((Finset.Ico a (a + L)).filter (fun x => r ∣ x)).card : ℕ) : ℝ) ≤ (L : ℝ) / (r : ℝ) + 1 := by sorry
