-- Prove2me | Theorems.hex_be.hex_f1.Thm_Formalism_WindowSums_pow_mem_ideal_of_le
-- name    : Formalism.WindowSums.pow_mem_ideal_of_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:08:11.915994+00:00
-- url     : https://prove2.me/theorems/bef1fe53-280a-5fa8-9e7d-7a01937f18e3
-- title:
--   Window Sums: pow mem ideal of le
-- statement:
--   The Window Sums construction uses the pow mem ideal of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/LeOfPowMemIdealOfDistinctTerms.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/LeOfPowMemIdealOfDistinctTerms.lean#L10-L41

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_19.hex_31.Def_Formalism_WindowSums_AnnihilatorPolynomials_DistinctTerms
import Definitions.hex_14.hex_04.Def_Formalism_WindowSums_AnnihilatorPolynomials_LeOfPowMemIdealOfDistinctTerms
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
open PowerSeries

theorem Formalism.WindowSums.pow_mem_ideal_of_le : PowMemIdealOfLe := by sorry
