-- Prove2me | Theorems.hex_51.hex_6b.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_nev_eq_sum
-- name    : GlobalTheory.CompanionTheory.LTPer.QGal.nev_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:07.994496+00:00
-- url     : https://prove2.me/theorems/516b8268-8683-5a97-9711-7026b837f1a7
-- title:
--   QGal: nev eq sum
-- statement:
--   The QGal construction uses the nev eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L62-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L62-L78

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_e0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUnique
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {R C : Type} [CommRing R] [CommRing C] [Algebra R C]

theorem GlobalTheory.CompanionTheory.LTPer.QGal.nev_eq_sum {y : C} {N D : ℕ} (hy : y ^ N = 0) (hD : N ≤ D) (φ : PowerSeries R) :
    nev y φ = ∑ i ∈ Finset.range D, algebraMap R C (PowerSeries.coeff i φ) * y ^ i := by sorry
