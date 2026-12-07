-- Prove2me | Theorems.hex_cc.hex_c2.Thm_GlobalTheory_CompanionTheory_LTPer_Nonv_ltIter_mem
-- name    : GlobalTheory.CompanionTheory.LTPer.Nonv.ltIter_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:59.203026+00:00
-- url     : https://prove2.me/theorems/ccc2b293-3556-5034-af7a-1b808034d798
-- title:
--   Nonv: lt Iter mem
-- statement:
--   The Nonv construction uses the lt Iter mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateIterateEventuallyZero.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateIterateEventuallyZero.lean#L74-L79

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_a9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateEventuallyZero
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Nonv
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}

theorem GlobalTheory.CompanionTheory.LTPer.Nonv.ltIter_mem (hE : PerEnv S F ϖ) (q : ℕ) {Q : B} (hQ : Q ∈ S) (n : ℕ) : ltIter ϖ q n Q ∈ S := by sorry
