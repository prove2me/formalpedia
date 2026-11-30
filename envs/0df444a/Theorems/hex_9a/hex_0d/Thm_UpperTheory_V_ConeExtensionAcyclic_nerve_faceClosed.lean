-- Prove2me | Theorems.hex_9a.hex_0d.Thm_UpperTheory_V_ConeExtensionAcyclic_nerve_faceClosed
-- name    : UpperTheory.V.ConeExtensionAcyclic.nerve_faceClosed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:28:38.897452+00:00
-- url     : https://prove2.me/theorems/9a0d9fca-038f-4610-bcbe-9eae4dff4bbe
-- title:
--   Cone Extension Acyclic: nerve face Closed
-- statement:
--   The Cone Extension Acyclic construction uses the nerve face Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/NerveFaceClosed.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConvexNerveComplexes/NerveFaceClosed.lean#L24-L27

import Mathlib
import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open UpperTheory UpperTheory.V UpperTheory.V.ConeExtensionAcyclic

theorem UpperTheory.V.ConeExtensionAcyclic.nerve_faceClosed {I F : Type*} (X : Set F) (A : I → Set F) : FaceClosed (nerve X A) := by sorry
