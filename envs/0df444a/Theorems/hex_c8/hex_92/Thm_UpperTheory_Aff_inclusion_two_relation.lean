-- Prove2me | Theorems.hex_c8.hex_92.Thm_UpperTheory_Aff_inclusion_two_relation
-- name    : UpperTheory.Aff.inclusion_two_relation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:34.01274+00:00
-- url     : https://prove2.me/theorems/c89275f0-8a74-5787-ad43-f44b2f2f6303
-- title:
--   Aff: inclusion two relation
-- statement:
--   The Aff construction uses the inclusion two relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L235-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L235-L235

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Aff
variable (D : Type) [CommRing D]
variable {D}
variable (D)

theorem UpperTheory.Aff.inclusion_two_relation (d : ℕ) : (incl2 D d).Rel := by sorry
