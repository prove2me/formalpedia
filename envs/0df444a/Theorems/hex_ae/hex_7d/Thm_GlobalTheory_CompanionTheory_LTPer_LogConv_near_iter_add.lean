-- Prove2me | Theorems.hex_ae.hex_7d.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_iter_add
-- name    : GlobalTheory.CompanionTheory.LTPer.LogConv.near_iter_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:29.483338+00:00
-- url     : https://prove2.me/theorems/ae7d7124-3618-5c4d-b9b7-a18b706dfd92
-- title:
--   Log Conv: near iter add
-- statement:
--   The Log Conv construction uses the near iter add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateScaledIterateTends.lean#L139-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateScaledIterateTends.lean#L139-L146

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_2d.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateScaledIterateTends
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogConv
variable {B : Type} [CommRing B] {S : Subring B} {ϖ : B} {J : Ideal B}
variable {F : ℕ → Ideal B}

theorem GlobalTheory.CompanionTheory.LTPer.LogConv.near_iter_add (E : PerEnv S F ϖ) {q : ℕ} (hq : 2 ≤ q) {Q : B} {k n0 : ℕ}
    (h : Near S ϖ (F k) 1 (ltIter ϖ q n0 Q)) (j : ℕ) :
    Near S ϖ (F k) (1 + j) (ltIter ϖ q (n0 + j) Q) := by sorry
