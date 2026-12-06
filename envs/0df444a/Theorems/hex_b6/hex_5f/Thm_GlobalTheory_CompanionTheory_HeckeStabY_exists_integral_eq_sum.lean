-- Prove2me | Theorems.hex_b6.hex_5f.Thm_GlobalTheory_CompanionTheory_HeckeStabY_exists_integral_eq_sum
-- name    : GlobalTheory.CompanionTheory.HeckeStabY.exists_integral_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:26:10.806733+00:00
-- url     : https://prove2.me/theorems/b65f3e7e-e9fe-59bb-9bde-ae97d58e10bc
-- title:
--   Hecke Stab Y: exists integral eq sum
-- statement:
--   The Hecke Stab Y construction uses the exists integral eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIntegralEqSum.lean#L10-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIntegralEqSum.lean#L10-L74

import Mathlib
import Definitions.hex_66.hex_c9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ThetaFixedGlobalOfTraceInputs
import Definitions.hex_de.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntegralEqSum
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeStabY

theorem GlobalTheory.CompanionTheory.HeckeStabY.exists_integral_eq_sum {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (h : G → ℂ) (hc : HasCompactSupport h) :
    ∃ S : Finset G, ∀ F : G → ℂ, (∀ g, ∀ k ∈ K, F (g * k) = F g) → (∀ g, h g = 0 → F g = 0) →
      ∫ g, F g ∂μ = ((μ.real (K : Set G) : ℝ) : ℂ) * ∑ s ∈ S, F s := by sorry
