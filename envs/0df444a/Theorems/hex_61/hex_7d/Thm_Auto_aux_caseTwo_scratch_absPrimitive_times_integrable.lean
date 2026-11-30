-- Prove2me | Theorems.hex_61.hex_7d.Thm_Auto_aux_caseTwo_scratch_absPrimitive_times_integrable
-- name    : Auto.aux_caseTwo.scratch_absPrimitive_times_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:24:48.960893+00:00
-- url     : https://prove2.me/theorems/617d8b4b-f8fa-54de-a258-caf5453205e5
-- title:
--   aux case Two: scratch abs Primitive times integrable
-- statement:
--   The aux case Two construction uses the scratch abs Primitive times integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9301-L9321
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9301-L9321

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo

theorem Auto.aux_caseTwo.scratch_absPrimitive_times_integrable
    {rho K : ℝ → ℝ} {A s : ℝ} (hcont : Continuous rho) (hrho : Integrable rho)
    (hA : 0 ≤ A) (hs : 0 < s)
    (hprimitiveBound : ∀ p : ℝ,
      |∫ q : ℝ in Set.Iic p, rho q| ≤ A * s * scaledBracketBump 2 s p)
    (hK : Integrable K) :
    Integrable (fun p : ℝ => |∫ q : ℝ in Set.Iic p, rho q| * K p) := by sorry
