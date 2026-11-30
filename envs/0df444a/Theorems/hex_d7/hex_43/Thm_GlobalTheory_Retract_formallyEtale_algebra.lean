-- Prove2me | Theorems.hex_d7.hex_43.Thm_GlobalTheory_Retract_formallyEtale_algebra
-- name    : GlobalTheory.Retract.formallyEtale_algebra
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T19:22:41.925254+00:00
-- url     : https://prove2.me/theorems/d743a72b-1c94-4284-8291-8a579b0877da
-- title:
--   Retract: formally Etale algebra
-- statement:
--   The Retract construction uses the formally Etale algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/LocallyOfFinitePresentation.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/LocallyOfFinitePresentation.lean#L63-L65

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

theorem GlobalTheory.Retract.formallyEtale_algebra [Algebra.FormallyEtale R B] : Algebra.FormallyEtale R A := by sorry
