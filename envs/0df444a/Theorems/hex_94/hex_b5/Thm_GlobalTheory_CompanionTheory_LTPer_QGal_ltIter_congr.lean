-- Prove2me | Theorems.hex_94.hex_b5.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_ltIter_congr
-- name    : GlobalTheory.CompanionTheory.LTPer.QGal.ltIter_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:43.558686+00:00
-- url     : https://prove2.me/theorems/94b5646d-e280-502c-b791-8cad3d9aa169
-- title:
--   QGal: lt Iter congr
-- statement:
--   The QGal construction uses the lt Iter congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L20-L33

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_e0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUnique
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

theorem GlobalTheory.CompanionTheory.LTPer.QGal.ltIter_congr {A : Type} [CommRing A] (w s : A) (q : ℕ) (hq : (q : A) = w * s) (a b c : A)
    (h : a - b = w * c) (n : ℕ) : ∃ d, ltIter w q n a - ltIter w q n b = w ^ (n + 1) * d := by sorry
