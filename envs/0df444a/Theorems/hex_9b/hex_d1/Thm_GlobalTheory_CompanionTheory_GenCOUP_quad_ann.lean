-- Prove2me | Theorems.hex_9b.hex_d1.Thm_GlobalTheory_CompanionTheory_GenCOUP_quad_ann
-- name    : GlobalTheory.CompanionTheory.GenCOUP.quad_ann
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:54:09.683699+00:00
-- url     : https://prove2.me/theorems/9bd19430-e27f-5246-b7d0-2ac1892f4fd6
-- title:
--   Gen COUP: quad ann
-- statement:
--   The Gen COUP construction uses the quad ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean#L462-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean#L462-L472

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {R : Type} [Ring R] [Algebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.GenCOUP.quad_ann (a b : ι → R) (haa : ∀ i j, a i * a j + a j * a i = 0)
    (hab : ∀ i j, a i * b j + b j * a i = if i = j then 1 else 0) (c : ι → ι → ℂ) (m : ι) :
    (∑ i, ∑ k, c i k • (b k * a i)) * a m - a m * (∑ i, ∑ k, c i k • (b k * a i)) = - ∑ l, c l m • a l := by sorry
