-- Prove2me | Theorems.hex_89.hex_82.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_finiteRing_sq_sub_mul_sq_eq_of_card
-- name    : GlobalTheory.CompanionTheory.LTPer.QGal.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:37:16.299925+00:00
-- url     : https://prove2.me/theorems/8982d812-46c7-562e-8e9e-07541c59b6ed
-- title:
--   QGal: finite Ring sq sub mul sq eq of card
-- statement:
--   The QGal construction uses the finite Ring sq sub mul sq eq of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L157-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L157-L278

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_e0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUnique
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.QGal
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}

theorem GlobalTheory.CompanionTheory.LTPer.QGal.finiteRing_sq_sub_mul_sq_eq_of_card {R C : Type} [CommRing R] [CommRing C] [Algebra R C] (env : PerEnv S F ϖ) (k m : ℕ) (mk : S →+* C)
    (hnear : ∀ x : S, mk x = 0 ↔ Near S ϖ (F k) m (x : B)) (h : R →+* B) (h' : R →+* S)
    (hh : ∀ c, (h' c : B) = h c) (hmk : ∀ c, mk (h' c) = algebraMap R C c)
    (π : R) (hπ : h π = ϖ) (q : ℕ) (hq2 : 2 ≤ q) (s : B) (hsS : s ∈ S) (hs : (q : B) = ϖ * s)
    (φ : PowerSeries R) (h0 : PowerSeries.constantCoeff φ = 0)
    (hc : PowerSeries.subst φ (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R)
      = PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) φ)
    (σ : B →+* B) (hσS : ∀ s ∈ S, σ s ∈ S) (hσϖ : σ ϖ = ϖ)
    (v : ℕ → B) (hvS : ∀ n, v n ∈ S) (hv : ∀ n, v (n + 1) ^ q = v n)
    (M : ℕ) (s0 : B) (hs0 : s0 ∈ S) (hf0 : v 0 ^ M - ϖ ^ 1 * s0 ∈ F 1)
    (Q : B) (hQS : Q ∈ S) (hQ : ∀ n, ∃ a ∈ S, Q - ltIter ϖ q n (v n) = ϖ ^ (n + 1) * a)
    (hE : ∀ n, EvalMod S F ϖ h φ (v n) (σ (v n)) 1) :
    ∃ D, ∀ D' ≥ D, Near S ϖ (F k) m
      ((∑ i ∈ Finset.range D', h (PowerSeries.coeff i φ) * Q ^ i) - σ Q) := by sorry
