-- Prove2me | Theorems.hex_c7.hex_6a.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_est
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.est
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:07.173729+00:00
-- url     : https://prove2.me/theorems/c76a5a54-ba02-5b2f-b32b-ae5357b6fa10
-- title:
--   Log Gal: est
-- statement:
--   The Log Gal construction uses the est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L308-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L308-L326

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

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.est (E : PerEnv S F ϖ) {ϖ' : B} (hϖ' : ϖ * ϖ' = 1) {y : ℕ → B} (hy : ∀ n, y n ∈ S) {t : B}
    {c N₀ k : ℕ} (h0 : ∀ n ≥ N₀, Near S ϖ (F k) 0 (ϖ ^ c * (ϖ' ^ n * y n - t))) (e : ℕ) :
    ∃ u ∈ S, y (e + (c + N₀)) - ϖ ^ e * u ∈ F k := by sorry
