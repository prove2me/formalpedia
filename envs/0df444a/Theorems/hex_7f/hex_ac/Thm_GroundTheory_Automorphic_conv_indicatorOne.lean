-- Prove2me | Theorems.hex_7f.hex_ac.Thm_GroundTheory_Automorphic_conv_indicatorOne
-- name    : GroundTheory.Automorphic.conv_indicatorOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:24:57.796443+00:00
-- url     : https://prove2.me/theorems/7fac9849-ea59-5ccc-81f8-46716bb92ab9
-- title:
--   Automorphic: conv indicator One
-- statement:
--   The Automorphic construction uses the conv indicator One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L203-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L203-L223

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_a2.hex_bd.Def_GroundTheory_AutomorphicForms_KernelTraceComp
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]

theorem GroundTheory.Automorphic.conv_indicatorOne (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (f : CompactlySupportedContinuousMap G ℂ) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (x : G) :
    conv μ f (indicatorOne K hK) x = (μ.real (K : Set G) : ℂ) * f x := by sorry
