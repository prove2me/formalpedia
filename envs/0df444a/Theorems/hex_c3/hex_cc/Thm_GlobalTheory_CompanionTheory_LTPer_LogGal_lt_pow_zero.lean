-- Prove2me | Theorems.hex_c3.hex_cc.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_lt_pow_zero
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.lt_pow_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:31.882885+00:00
-- url     : https://prove2.me/theorems/c3cca318-1ef8-5750-92f1-3188632a424c
-- title:
--   Log Gal: lt pow zero
-- statement:
--   The Log Gal construction uses the lt pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L60-L63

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
variable {R A : Type} [CommRing R] [CommRing A]

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.lt_pow_zero {y c : A} {q D : ℕ} (hq : 2 ≤ q) (hy : y ^ D = 0) : (c * y + y ^ q) ^ D = 0 := by sorry
