-- Prove2me | Theorems.hex_75.hex_ac.Thm_Formalism_MainNotions_eventually_level_prime_coprime_stabiliser_of_design
-- name    : Formalism.MainNotions.eventually_level_prime_coprime_stabiliser_of_design
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:55:47.8064+00:00
-- url     : https://prove2.me/theorems/75ac7fd2-201b-5468-a64f-be9971442911
-- title:
--   Main Notions: eventually level prime coprime stabiliser of design
-- statement:
--   The Main Notions construction uses the eventually level prime coprime stabiliser of design property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/PlugDgt.lean#L10-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/PlugDgt.lean#L10-L100

import Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_71.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_PlugDgt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Pk

theorem Formalism.MainNotions.eventually_level_prime_coprime_stabiliser_of_design {𝒞 : FamClass} {C0 eps : ℝ} {Fm : FamP eps} (hc : Des 𝒞 C0 Fm) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), WeightDegreeSizes.LevelPrimeCoprimeStabiliser (Fm.D x i) := by sorry
