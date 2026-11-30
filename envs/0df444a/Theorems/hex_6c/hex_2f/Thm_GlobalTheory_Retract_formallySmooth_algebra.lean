-- Prove2me | Theorems.hex_6c.hex_2f.Thm_GlobalTheory_Retract_formallySmooth_algebra
-- name    : GlobalTheory.Retract.formallySmooth_algebra
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:10:48.520823+00:00
-- url     : https://prove2.me/theorems/6c2f3f81-0015-4a8b-97b7-ad3aeab429b0
-- title:
--   Retract: formally Smooth algebra
-- statement:
--   The Retract construction uses the formally Smooth algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/LocallyOfFinitePresentation.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/LocallyOfFinitePresentation.lean#L53-L57

import Mathlib
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
open GlobalTheory GlobalTheory.Retract
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (s : A →ₐ[R] B) (p : B →ₐ[R] A) (h : p.comp s = AlgHom.id R A)
include h

theorem GlobalTheory.Retract.formallySmooth_algebra [Algebra.FormallySmooth R B] : Algebra.FormallySmooth R A := by sorry
