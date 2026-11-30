-- Prove2me | Theorems.hex_af.hex_0c.Thm_pac_sample_complexity_sandwich
-- name    : pac_sample_complexity_sandwich
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:36:41.192325+00:00
-- url     : https://prove2.me/theorems/af0cce89-71ba-4ed8-ae89-1656d425d094
-- title:
--   pac sample complexity sandwich: pac sample complexity sandwich
-- statement:
--   Quantitative sample-complexity sandwich attached to any PAC witness.
--       Packages: (1) PAC guarantee, (2) SampleComplexity ≤ mf,
--       (3) NFL/VC lower bound on both SampleComplexity and mf.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/FormalLearningTheory/Theorem/PAC.lean#L202-L236
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/FormalLearningTheory/Theorem/PAC.lean#L202-L236

module
public import Definitions.hex_bf.hex_55.Def_LeanPool_FormalLearningTheory_Complexity_Rademacher
public import Definitions.hex_3a.hex_20.Def_LeanPool_FormalLearningTheory_Complexity_Compression
public import Definitions.hex_9c.hex_04.Def_LeanPool_FormalLearningTheory_Bridge
public import Definitions.hex_0b.hex_92.Def_LeanPool_FormalLearningTheory_Complexity_Measurability
public import Definitions.hex_25.hex_b7.Def_LeanPool_FormalLearningTheory_Complexity_GeneralizationResults
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Definitions.hex_43.hex_97.Def_LeanPool_FormalLearningTheory_Theorem_PAC
set_option autoImplicit true
@[expose] public section
public section
universe u v

theorem pac_sample_complexity_sandwich (X : Type u) [MeasurableSpace X]
    [MeasurableSingletonClass X]
    (C : ConceptClass X Bool)
    [MeasurableConceptClass X C] :
    PACLearnable X C →
      ∃ (L : BatchLearner X Bool) (mf : ℝ → ℝ → ℕ),
        (∀ (ε δ : ℝ), 0 < ε → 0 < δ →
          ∀ (D : MeasureTheory.Measure X), MeasureTheory.IsProbabilityMeasure D →
            ∀ c ∈ C,
              MeasureTheory.Measure.pi (fun _ : Fin (mf ε δ) => D)
                { xs : Fin (mf ε δ) → X |
                  D { x | L.learn (fun i => (xs i, c (xs i))) x ≠ c x }
                    ≤ ENNReal.ofReal ε }
                ≥ ENNReal.ofReal (1 - δ)) ∧
        (∀ (ε δ : ℝ), 0 < ε → 0 < δ →
          SampleComplexity X C ε δ ≤ mf ε δ) ∧
        (∀ (d : ℕ), VCDim X C = d →
          ∀ (ε δ : ℝ), 0 < ε → ε ≤ 1 / 4 →
            0 < δ → δ ≤ 1 → δ ≤ 1 / 7 → 1 ≤ d →
            Nat.ceil ((d - 1 : ℝ) / 2) ≤ SampleComplexity X C ε δ ∧
            Nat.ceil ((d - 1 : ℝ) / 2) ≤ mf ε δ) := by sorry
