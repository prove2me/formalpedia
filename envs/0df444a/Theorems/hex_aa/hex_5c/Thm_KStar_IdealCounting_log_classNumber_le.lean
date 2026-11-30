-- Prove2me | Theorems.hex_aa.hex_5c.Thm_KStar_IdealCounting_log_classNumber_le
-- name    : KStar.IdealCounting.log_classNumber_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:48:23.613112+00:00
-- url     : https://prove2.me/theorems/aa5c6191-16fe-4660-9ae4-64679d84fc2e
-- title:
--   Ideal Counting: log class Number le
-- statement:
--   The Ideal Counting construction uses the log class Number le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealCounting/ClassC.lean#L63-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealCounting/ClassC.lean#L63-L93

import Definitions.hex_08.hex_f8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassA
import Definitions.hex_c2.hex_c5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassB
import Definitions.hex_1d.hex_90.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.IdealCounting
open NumberField

theorem KStar.IdealCounting.log_classNumber_le (K : Type*) [Field K] [NumberField K] :
    Real.log (classNumber K) ≤ Real.log |(discr K : ℝ)| / 2 +
      Module.finrank ℚ K * Real.log (1 + Real.log |(discr K : ℝ)| / 2) := by sorry
