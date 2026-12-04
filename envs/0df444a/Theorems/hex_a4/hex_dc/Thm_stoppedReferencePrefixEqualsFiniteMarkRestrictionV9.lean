-- Prove2me | Theorems.hex_a4.hex_dc.Thm_stoppedReferencePrefixEqualsFiniteMarkRestrictionV9
-- name    : stoppedReferencePrefixEqualsFiniteMarkRestrictionV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:59:33.633443+00:00
-- url     : https://prove2.me/theorems/a4dceb90-eb0f-5e20-8c7b-b2609b1dbedc
-- title:
--   Before killing, stopped prefixes contain only finite marks
-- statement:
--   Before the first lethal point, a stopped prefix equals the finite-mark prefix of the full measure.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedReferencePrefixEqualsFiniteMarkRestrictionV9
    {M : Type} [MeasurableSpace M] (N : Measure (NNReal × M))
    (A : Set (NNReal × M))
    (hAtoms : N = Measure.sum (fun a : A => Measure.dirac a.val))
    (I : Set M) (hI : MeasurableSet I)
    (l : WithTop NNReal) (s : NNReal) (hs : (s : WithTop NNReal) < l)
    (hFirst : ∀ a ∈ A, a.2 ∈ I → l ≤ (a.1 : WithTop NNReal)) :
    let E := NNReal × M
    ((N.restrict {a : E | (a.1 : WithTop NNReal) < l}).restrict {a : E | a.1 ≤ s}) =
      ((N.restrict {a : E | a.2 ∉ I}).restrict {a : E | a.1 ≤ s}) := by sorry
