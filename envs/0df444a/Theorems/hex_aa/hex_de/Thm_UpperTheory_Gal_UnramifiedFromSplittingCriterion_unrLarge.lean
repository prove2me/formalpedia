-- Prove2me | Theorems.hex_aa.hex_de.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_unrLarge
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.unrLarge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:20.842131+00:00
-- url     : https://prove2.me/theorems/aade7017-f9d8-5eb6-b49c-34ab1be14596
-- title:
--   Unramified From Splitting Criterion: unr Large
-- statement:
--   The Unramified From Splitting Criterion construction uses the unr Large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/UnrLarge.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/UnrLarge.lean#L34-L39

import Mathlib
import Definitions.hex_0d.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertSplitAlt
import Definitions.hex_9a.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_UnrLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.unrLarge : UnrLarge := by sorry
