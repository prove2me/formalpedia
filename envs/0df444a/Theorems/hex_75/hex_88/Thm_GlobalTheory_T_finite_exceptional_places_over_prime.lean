-- Prove2me | Theorems.hex_75.hex_88.Thm_GlobalTheory_T_finite_exceptional_places_over_prime
-- name    : GlobalTheory.T.finite_exceptional_places_over_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:31:05.842333+00:00
-- url     : https://prove2.me/theorems/75889647-cb46-5911-be1b-da0ef1af2d98
-- title:
--   T: finite exceptional places over prime
-- statement:
--   The T construction uses the finite exceptional places over prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteExceptionalPlacesOverPrimeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteExceptionalPlacesOverPrimeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteExceptionalPlacesOverPrime
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_2c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteExceptionalPlacesOverPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_exceptional_places_over_prime : ∀ (D : D7) (l : ℕ), l.Prime → ∃ F : Finset (PlE D.host), ∀ v, v ∉ F → v ∉ placesOver D.host.E l ∧ v ∉ placesS D l := by sorry
