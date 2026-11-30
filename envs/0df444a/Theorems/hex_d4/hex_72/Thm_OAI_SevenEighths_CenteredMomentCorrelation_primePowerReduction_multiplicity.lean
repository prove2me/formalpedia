-- Prove2me | Theorems.hex_d4.hex_72.Thm_OAI_SevenEighths_CenteredMomentCorrelation_primePowerReduction_multiplicity
-- name    : OAI.SevenEighths.CenteredMomentCorrelation.primePowerReduction_multiplicity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:42:11.886596+00:00
-- url     : https://prove2.me/theorems/d4729ef9-6670-4858-9bdc-dbe3a7304441
-- title:
--   Centered Moment Correlation: prime Power Reduction multiplicity
-- statement:
--   The Centered Moment Correlation construction uses the prime Power Reduction multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Moments/PrimePower.lean#L25-L36
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Moments/PrimePower.lean#L25-L36

import Definitions.hex_82.hex_62.Def_OAI_NumberTheory_DirichletL_Moments_Correlation
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Definitions.hex_e8.hex_4d.Def_OAI_NumberTheory_DirichletL_Moments_PrimePower
set_option autoImplicit false
open OAI
open scoped BigOperators Classical
open NumberField
open OAI.SevenEighths OAI.SevenEighths.CenteredMomentCorrelation
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
attribute [local instance] OAI.SevenEighths.CenteredMomentCorrelation._p2m_local_instance_3727eb8614_14

theorem OAI.SevenEighths.CenteredMomentCorrelation.primePowerReduction_multiplicity (P : Ideal (𝓞 K)) {c : ℕ} (hc : 1 ≤ c)
    [Fintype (𝓞 K ⧸ P ^ c)] [Fintype (𝓞 K ⧸ P)] :
    reductionMultiplicity (primePowerReduction P hc) = Ideal.absNorm P ^ (c - 1) := by sorry
