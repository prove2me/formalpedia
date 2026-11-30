-- Prove2me | Theorems.hex_b6.hex_c1.Thm_GlobalTheory_FiltrationMultiplicative_isFirst_exists
-- name    : GlobalTheory.FiltrationMultiplicative.isFirst_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T13:24:54.794927+00:00
-- url     : https://prove2.me/theorems/b6c13993-cd95-4703-88d5-bbf5520b3e64
-- title:
--   Filtration Multiplicative: is First exists
-- statement:
--   The Filtration Multiplicative construction uses the is First exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiltLePow.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiltLePow.lean#L84-L88

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiltLePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.FiltrationMultiplicative
variable {O : Type} [CommRing O] [IsLocalRing O]

theorem GlobalTheory.FiltrationMultiplicative.isFirst_exists {a : ℕ} {m : Fin a →₀ ℕ} (hm : m ≠ 0) : ∃ i, IsFirst m i := by sorry
