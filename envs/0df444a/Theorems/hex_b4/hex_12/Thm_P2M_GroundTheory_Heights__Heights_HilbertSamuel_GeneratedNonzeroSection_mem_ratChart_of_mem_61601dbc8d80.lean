-- Prove2me | Theorems.hex_b4.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_mem_ratChart_of_mem_61601dbc8d80
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_mem_ratChart_of_mem_61601dbc8d80
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:22.07413+00:00
-- url     : https://prove2.me/theorems/b412c6be-c994-5ffc-84b9-db73dc38dc09
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section mem rat Chart of mem 61601dbc8d80: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section mem rat Cha
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section mem rat Chart of mem 61601dbc8d80 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section mem rat Chart of mem 61601dbc8d80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L367-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L367-L368

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_mem_ratChart_of_mem_61601dbc8d80 {c : ∀ k, ι k} {w : Ω} (hw : w ∈ chartRingZ y c) : w ∈ ratChart y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNonzeroSection».«mem_ratChart_of_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_mem_ratChart_of_mem_61601dbc8d80
