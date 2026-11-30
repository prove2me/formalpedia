-- Prove2me | Theorems.hex_8a.hex_e8.Thm_GlobalTheory_SnMass_VolN_absNorm_dInv_eq_abs_discr_pow_inv
-- name    : GlobalTheory.SnMass.VolN.absNorm_dInv_eq_abs_discr_pow_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:02:35.086876+00:00
-- url     : https://prove2.me/theorems/8ae894ae-d333-539c-b023-7a79545e4597
-- title:
--   Vol N: abs Norm d Inv eq abs discr pow inv
-- statement:
--   The Vol N construction uses the abs Norm d Inv eq abs discr pow inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsNormInverseDifferentIdealPowEqDiscr.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsNormInverseDifferentIdealPowEqDiscr.lean#L9-L17

import Mathlib
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_83.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsNormInverseDifferentIdealPowEqDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN

theorem GlobalTheory.SnMass.VolN.absNorm_dInv_eq_abs_discr_pow_inv :
    ∀ (K : Type) [Field K] [NumberField K] (j : ℕ),
      (FractionalIdeal.absNorm (dInv K j) : ℝ) = (|(discr K : ℝ)| ^ j)⁻¹ := by sorry
