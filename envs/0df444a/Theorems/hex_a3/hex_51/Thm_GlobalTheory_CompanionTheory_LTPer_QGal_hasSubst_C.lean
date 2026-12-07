-- Prove2me | Theorems.hex_a3.hex_51.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_hasSubst_C
-- name    : GlobalTheory.CompanionTheory.LTPer.QGal.hasSubst_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:06.595714+00:00
-- url     : https://prove2.me/theorems/a3516fec-a010-50af-bc0c-23fa2b059325
-- title:
--   QGal: has Subst C
-- statement:
--   The QGal construction uses the has Subst C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L51-L53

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
variable {R C : Type} [CommRing R] [CommRing C] [Algebra R C]

theorem GlobalTheory.CompanionTheory.LTPer.QGal.hasSubst_C {y : C} (hy : IsNilpotent y) : PowerSeries.HasSubst (PowerSeries.C y : PowerSeries C) := by sorry
