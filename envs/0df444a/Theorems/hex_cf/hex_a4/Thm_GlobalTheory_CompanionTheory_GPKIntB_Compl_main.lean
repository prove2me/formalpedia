-- Prove2me | Theorems.hex_cf.hex_a4.Thm_GlobalTheory_CompanionTheory_GPKIntB_Compl_main
-- name    : GlobalTheory.CompanionTheory.GPKIntB.Compl.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:49:03.24287+00:00
-- url     : https://prove2.me/theorems/cfa451ca-e4cf-55f4-8ecb-9917ededcf33
-- title:
--   Compl: main
-- statement:
--   The Compl construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3ComplexTorusIntegralNeTop.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3ComplexTorusIntegralNeTop.lean#L53-L65

import Mathlib
import Definitions.hex_be.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TauL
import Definitions.hex_1b.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3ComplexTorusIntegralNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection
open scoped NumberField.AdeleRing ValuativeRel ENNReal
open Ad3 Ad3.K Ad3.K.GPK GlobalTheory.CompanionTheory.GPKIntB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GPKIntB GlobalTheory.CompanionTheory.GPKIntB.Compl

theorem GlobalTheory.CompanionTheory.GPKIntB.Compl.main : ∀ (k : ℕ) (V : Submodule ℂ (GL (Fin 3) ℂ → ℂ)) (E E' : Fin 3 → Fin 3 → Module.End ℂ V), WhC k V E E' → ∀ W ∈ V, Continuous W ∧ ∫⁻ t : ℂˣ, (∫⁻ z, ‖W (mm t z)‖ₑ ∂volC) * ENNReal.ofReal ((‖(t : ℂ)‖ ^ 2) ^ (-(5 / 2 : ℝ))) ∂mulC ≠ ∞ := by sorry
