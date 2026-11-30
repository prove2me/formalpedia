-- Prove2me | Theorems.hex_6d.hex_66.Thm_GlobalTheory_T_hostField_galois_degree_discr_conj_moves_primes
-- name    : GlobalTheory.T.hostField_galois_degree_discr_conj_moves_primes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:22:05.384604+00:00
-- url     : https://prove2.me/theorems/6d66e162-46d6-5cbc-8989-fc22ab462071
-- title:
--   T: host Field galois degree discr conj moves primes
-- statement:
--   The T construction uses the host Field galois degree discr conj moves primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HostFieldGaloisDegreeDiscrConjMovesPrimesStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HostFieldGaloisDegreeDiscrConjMovesPrimesStatement.lean#L12-L13

import Mathlib
import Definitions.hex_66.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimes
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open Formalism.BasicNotions Formalism.MainNotions IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hostField_galois_degree_discr_conj_moves_primes : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E), IsGalois ℚ D.host.E ∧ Module.finrank ℚ D.host.E = 4 * D.R.ord ∧ (∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr D.host.E → p ∣ D.host.condN) ∧ ∀ p ∈ D.host.condN.primeFactors, p.Prime ∧ ∀ 𝔭 : Ideal (𝓞 D.host.E), 𝔭.IsPrime → (p : 𝓞 D.host.E) ∈ 𝔭 → ∃ x ∈ 𝔭, H.bar x ∉ 𝔭 := by sorry
