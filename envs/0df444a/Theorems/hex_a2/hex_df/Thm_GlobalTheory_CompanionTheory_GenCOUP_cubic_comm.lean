-- Prove2me | Theorems.hex_a2.hex_df.Thm_GlobalTheory_CompanionTheory_GenCOUP_cubic_comm
-- name    : GlobalTheory.CompanionTheory.GenCOUP.cubic_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:54:07.29817+00:00
-- url     : https://prove2.me/theorems/a2dfa109-264e-52f8-a2d3-e5f8a77e3c8a
-- title:
--   Gen COUP: cubic comm
-- statement:
--   The Gen COUP construction uses the cubic comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean#L503-L556
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean#L503-L556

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

theorem GlobalTheory.CompanionTheory.GenCOUP.cubic_comm (a b : ι → R) (haa : ∀ i j, a i * a j + a j * a i = 0)
    (hbb : ∀ i j, b i * b j + b j * b i = 0)
    (hab : ∀ i j, a i * b j + b j * a i = if i = j then 1 else 0) (c : ι → ι → ℂ) (t : ι → ι → ι → ℂ)
    (h : ∀ I J κ, ∑ k, t I J k * c k κ = ∑ j, t I j κ * c J j + ∑ i, t i J κ * c I i) :
    Commute (∑ i, ∑ k, c i k • (b k * a i)) (∑ i, ∑ j, ∑ k, t i j k • (b k * a j * a i)) := by sorry
