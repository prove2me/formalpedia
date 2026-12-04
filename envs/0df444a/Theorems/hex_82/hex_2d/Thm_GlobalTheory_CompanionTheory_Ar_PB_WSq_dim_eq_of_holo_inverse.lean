-- Prove2me | Theorems.hex_82.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_dim_eq_of_holo_inverse
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.dim_eq_of_holo_inverse
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:19:46.215509+00:00
-- url     : https://prove2.me/theorems/822dac64-ef5c-54dd-86a7-0622fe448155
-- title:
--   WSq: dim eq of holo inverse
-- statement:
--   The WSq construction uses the dim eq of holo inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAnalyticDimensionCount.lean#L12-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAnalyticDimensionCount.lean#L12-L75

import Mathlib
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_bc.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagBundlePartialBlockMapStatement
import Definitions.hex_70.hex_61.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDimensionCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.dim_eq_of_holo_inverse {a b : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : FinHolAtlas a X) (B : FinHolAtlas b Y) (f : X → Y) (g : Y → X)
    (hf : HoloMap A B f) (hg : HoloMap B A g) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (x : X) :
    a = b := by sorry
