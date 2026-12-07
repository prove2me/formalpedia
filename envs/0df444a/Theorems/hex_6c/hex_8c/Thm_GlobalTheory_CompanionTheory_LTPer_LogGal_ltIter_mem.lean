-- Prove2me | Theorems.hex_6c.hex_8c.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_ltIter_mem
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.ltIter_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:37.636478+00:00
-- url     : https://prove2.me/theorems/6c8c2806-4a0c-5919-ba47-2206d315743f
-- title:
--   Log Gal: lt Iter mem
-- statement:
--   The Log Gal construction uses the lt Iter mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L228-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L228-L233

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

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.ltIter_mem (hϖ : ϖ ∈ S) (q n : ℕ) {x : B} (hx : x ∈ S) : ltIter ϖ q n x ∈ S := by sorry
