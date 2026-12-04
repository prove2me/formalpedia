-- Prove2me | Theorems.hex_91.hex_0d.Thm_Formalism_MainNotions_TestSideCounting_top_add_spec
-- name    : Formalism.MainNotions.TestSideCounting.top_add_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:48:47.303591+00:00
-- url     : https://prove2.me/theorems/910d9532-ec78-5951-b60c-50953628dfb5
-- title:
--   Test Side Counting: top add spec
-- statement:
--   The Test Side Counting construction uses the top add spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestCloudBOfTop.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestCloudBOfTop.lean#L31-L33

import Definitions.hex_44.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_VFlatSupported
import Definitions.hex_88.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial

theorem Formalism.MainNotions.TestSideCounting.top_add_spec {n' m : ℕ} (TT : Finset (Fin n')) (X : Fin n' → Fin (m + 1) → ℤ) : X = topW TT X + specW TT X := by sorry
