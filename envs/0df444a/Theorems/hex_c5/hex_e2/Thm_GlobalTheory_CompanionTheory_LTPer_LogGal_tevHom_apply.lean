-- Prove2me | Theorems.hex_c5.hex_e2.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_tevHom_apply
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.tevHom_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:29.773289+00:00
-- url     : https://prove2.me/theorems/c5e23728-7340-5eea-86e9-65e0e618cf87
-- title:
--   Log Gal: tev Hom apply
-- statement:
--   The Log Gal construction uses the tev Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L49-L50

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

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.tevHom_apply (g : R →+* A) (y : A) (D : ℕ) (hy : y ^ D = 0) (ψ : PowerSeries R) :
    tevHom g y D hy ψ = tev g y D ψ := by sorry
