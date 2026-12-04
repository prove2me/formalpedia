-- Prove2me | Theorems.hex_99.hex_52.Thm_GlobalTheory_Orb_conv_add_left
-- name    : GlobalTheory.Orb.conv_add_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:31.338902+00:00
-- url     : https://prove2.me/theorems/9952b8e4-b114-59ca-909d-71d5effcf841
-- title:
--   Orb: conv add left
-- statement:
--   The Orb construction uses the conv add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L175-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L175-L181

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

theorem GlobalTheory.Orb.conv_add_left {f₁ f₂ f' : G → ℂ} (h₁ : Continuous f₁) (c₁ : HasCompactSupport f₁) (h₂ : Continuous f₂)
    (c₂ : HasCompactSupport f₂) (h' : Continuous f') : conv μ (f₁ + f₂) f' = conv μ f₁ f' + conv μ f₂ f' := by sorry
