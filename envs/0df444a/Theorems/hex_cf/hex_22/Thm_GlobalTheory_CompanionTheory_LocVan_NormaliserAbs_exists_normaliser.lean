-- Prove2me | Theorems.hex_cf.hex_22.Thm_GlobalTheory_CompanionTheory_LocVan_NormaliserAbs_exists_normaliser
-- name    : GlobalTheory.CompanionTheory.LocVan.NormaliserAbs.exists_normaliser
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:03:11.310838+00:00
-- url     : https://prove2.me/theorems/cf22f09b-4f7e-53b4-b3c3-50b74da4209e
-- title:
--   Normaliser Abs: exists normaliser
-- statement:
--   The Normaliser Abs construction uses the exists normaliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralFiberDecompositionInvariant.lean#L9-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralFiberDecompositionInvariant.lean#L9-L127

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_4f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.NormaliserAbs

theorem GlobalTheory.CompanionTheory.LocVan.NormaliserAbs.exists_normaliser {H X : Type} [MeasurableSpace H] [MeasurableSpace X] (ν : Measure H)
    [SFinite ν]
    (act : H → X → X) (hact : Measurable (fun p : H × X => act p.1 p.2))
    (r : H → H → H) (hr : ∀ h₀, MeasurePreserving (r h₀) ν ν)
    (hrr : ∀ h₀ h x, act (r h₀ h) x = act h (act h₀ x))
    (D Z : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i)) (hZ : ∀ i, MeasurableSet (Z i))
    (hinv : ∀ i h x, act h x ∈ Z i ↔ x ∈ Z i) (hcov : ∀ x, ∃ i, x ∈ Z i)
    (hfin : ∀ i x, ν {h | act h x ∈ D i} ≠ ⊤)
    (hpos : ∀ i x, x ∈ Z i → ν {h | act h x ∈ D i} ≠ 0)
    (S : Set (X → X)) (hSD : ∀ s ∈ S, ∀ i x, s x ∈ D i ↔ x ∈ D i)
    (hSZ : ∀ s ∈ S, ∀ i x, s x ∈ Z i ↔ x ∈ Z i)
    (hSa : ∀ s ∈ S, ∀ h, ∃ s' ∈ S, ∀ x, act h (s x) = s' (act h x)) :
    ∃ ρ : X → ℝ≥0∞, Measurable ρ ∧ (∀ x, ∫⁻ h, ρ (act h x) ∂ν = 1) ∧
      ∀ s ∈ S, ∀ x, ρ (s x) = ρ x := by sorry
