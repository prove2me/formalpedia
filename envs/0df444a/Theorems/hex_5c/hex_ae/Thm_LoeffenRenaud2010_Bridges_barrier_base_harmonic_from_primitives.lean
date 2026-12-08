-- Prove2me | Theorems.hex_5c.hex_ae.Thm_LoeffenRenaud2010_Bridges_barrier_base_harmonic_from_primitives
-- name    : LoeffenRenaud2010.Bridges.barrier_base_harmonic_from_primitives
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:42:02.332841+00:00
-- url     : https://prove2.me/theorems/5cae1ac9-9890-5be0-b29b-94503f40eedf
-- title:
--   The affine base is q-harmonic from its primitive resolvents
-- statement:
--   Combine the generator of the affine extension with the two primitive residual identities.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_base_harmonic_from_primitives {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (S K x : ℝ) :
    let I := LoeffenRenaud2010.integratedScale W
    let J := fun y => ∫ z in (0 : ℝ)..y, I z
    DifferentiableAt ℝ I x → DifferentiableAt ℝ J x →
    (X.σ = 0 ∨ (ContDiffAt ℝ 2 I x ∧ ContDiffAt ℝ 2 J x)) →
    X.GeneratorIntegrable I x → X.GeneratorIntegrable J x →
    X.generator I x-q*I x=1 → X.generator J x-q*J x=x →
    X.GeneratorIntegrable (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x ∧
    X.generator (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x -
      q*(LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K x) = 0 := by
  sorry
