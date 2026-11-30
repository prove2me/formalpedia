-- Prove2me | Theorems.hex_b2.hex_7e.Thm_GlobalTheory_total_fractions_isArtinian_isReduced
-- name    : GlobalTheory.total_fractions_isArtinian_isReduced
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:49:46.62591+00:00
-- url     : https://prove2.me/theorems/b27e6f89-1961-4c68-968a-c0c654e8c498
-- title:
--   Global Theory: total fractions is Artinian is Reduced
-- statement:
--   The Global Theory construction uses the total fractions is Artinian is Reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionRingAwayEtaleDedekindArtinianReduced.lean#L32-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionRingAwayEtaleDedekindArtinianReduced.lean#L32-L55

import Mathlib
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingAwayEtaleDedekindArtinianReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.total_fractions_isArtinian_isReduced (R : Type) [CommRing R] [IsReduced R]
    [IsNoetherianRing R] : IsArtinianRing (FractionRing R) ∧ IsReduced (FractionRing R) := by sorry
