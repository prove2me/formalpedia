-- Prove2me | Theorems.hex_cf.hex_b3.Thm_ExoticMean_exotic_mean
-- name    : ExoticMean.exotic_mean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:56.271987+00:00
-- url     : https://prove2.me/theorems/cfb30c98-0648-5b23-b0ad-de7043015694
-- title:
--   Exotic Mean: exotic mean
-- statement:
--   **Lemma 3.2** (`lem:exotic-mean`). There is a linear map `m : L^∞_per → ℝ` which is
--   (a) positive and normalized, (b) invariant under every real translation, and
--   (c) different from the Lebesgue integral over a period.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L425-L437
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L425-L437

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47

theorem ExoticMean.exotic_mean :
    ∃ m : LinftyPer →ₗ[ℝ] ℝ,
      (Positive m ∧ m one = 1) ∧
      (∀ (f : LinftyPer) (a : ℝ), m (translate a f) = m f) ∧
      ∃ f : LinftyPer, m f ≠ integral01 f := by sorry
