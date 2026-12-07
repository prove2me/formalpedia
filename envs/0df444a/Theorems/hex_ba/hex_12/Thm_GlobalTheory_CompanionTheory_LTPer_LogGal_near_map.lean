-- Prove2me | Theorems.hex_ba.hex_12.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_near_map
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.near_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:01.64048+00:00
-- url     : https://prove2.me/theorems/ba120c3d-dca5-5fd8-9b65-3f1174a3ce97
-- title:
--   Log Gal: near map
-- statement:
--   The Log Gal construction uses the near map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L151-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L151-L156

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

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.near_map (σ : B →+* B) (hS : ∀ s ∈ S, σ s ∈ S) {J : Ideal B} (hJ : ∀ x ∈ J, σ x ∈ J)
    (hϖ : σ ϖ = ϖ) {m : ℕ} {x : B} (hx : Near S ϖ J m x) : Near S ϖ J m (σ x) := by sorry
