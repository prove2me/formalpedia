-- Prove2me | Theorems.hex_ac.hex_3c.Thm_UpperTheory_exists_bounded_denominator_of_local_integrality_conj
-- name    : UpperTheory.exists_bounded_denominator_of_local_integrality_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:29.989964+00:00
-- url     : https://prove2.me/theorems/ac3c0707-5253-575b-a81b-fb52f5ce91c0
-- title:
--   Upper Theory: exists bounded denominator of local integrality conj
-- statement:
--   The Upper Theory construction uses the exists bounded denominator of local integrality conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsBoundedDenominatorOfLocalIntegralityConj.lean#L40-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PAdicLatticeApproximation/ExistsBoundedDenominatorOfLocalIntegralityConj.lean#L40-L103

import Definitions.hex_2f.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFrameEx
import Definitions.hex_26.hex_63.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsBoundedDenominatorOfLocalIntegralityConj
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2

theorem UpperTheory.exists_bounded_denominator_of_local_integrality_conj :
    UpperTheory.Gal.W2.FInt → ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (S B : ∀ w : Fin G.m, Matrix (Fin G.n) (Fin G.n) (G.Fw w)), (∀ w, (S w).det ≠ 0) → (∀ w, (B w).det ≠ 0) → ∃ k : ℕ, ∀ y : Fin G.n → G.F, IntL (G := G) (fun w => S w *ᵥ (fun i => G.embW w (y i))) → IntL (G := G) (fun w => B w *ᵥ (fun i => G.embW w (IsCMField.complexConj G.F (y i)))) → ∃ (m : ℕ) (c : Fin G.n → 𝓞 G.F), m.Coprime p ∧ ∀ i, (c i : G.F) = ((m * p ^ k : ℕ) : G.F) * y i := by sorry
