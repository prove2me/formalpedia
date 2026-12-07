-- Prove2me | Theorems.hex_b2.hex_01.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_nilp_of_near
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.nilp_of_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:14.484149+00:00
-- url     : https://prove2.me/theorems/b20198f1-3fa1-51bc-855c-0660c30bc23a
-- title:
--   Log Gal: nilp of near
-- statement:
--   The Log Gal construction uses the nilp of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L191-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L191-L222

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem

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

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.nilp_of_near (E : PerEnv S F ϖ) (Q : S) {M : ℕ} (hN : Near S ϖ (F 1) 1 ((Q : B) ^ M))
    (k m : ℕ) : IsNilpotent (Ideal.Quotient.mk (nearI S F E.mem k m) Q) := by sorry
