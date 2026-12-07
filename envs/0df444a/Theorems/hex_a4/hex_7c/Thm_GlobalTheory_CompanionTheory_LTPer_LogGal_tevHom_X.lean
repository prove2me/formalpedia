-- Prove2me | Theorems.hex_a4.hex_7c.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_tevHom_X
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.tevHom_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:00.074472+00:00
-- url     : https://prove2.me/theorems/a47c861d-1b7c-5520-9f72-e8d10f5b2b9b
-- title:
--   Log Gal: tev Hom X
-- statement:
--   The Log Gal construction uses the tev Hom X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L56-L58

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

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.tevHom_X (g : R →+* A) (y : A) (D : ℕ) (hy : y ^ D = 0) :
    tevHom g y D hy PowerSeries.X = y := by sorry
