-- Prove2me | Theorems.hex_98.hex_6b.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_tev_gq
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.tev_gq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:55.27298+00:00
-- url     : https://prove2.me/theorems/986b2a04-8326-5e2f-a9f1-72fde4527b6a
-- title:
--   Log Gal: tev gq
-- statement:
--   The Log Gal construction uses the tev gq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L241-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L241-L248

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogGal
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.tev_gq (E : PerEnv S F ϖ) (h : R →+* B) (hh : ∀ c, h c ∈ S) (k m D : ℕ)
    (φ : PowerSeries R) (y : S) :
    ∃ p : S, (p : B) = ∑ i ∈ Finset.range D, h (PowerSeries.coeff i φ) * (y : B) ^ i ∧
      tev (gq E h hh k m) (Ideal.Quotient.mk _ y) D φ = Ideal.Quotient.mk _ p := by sorry
