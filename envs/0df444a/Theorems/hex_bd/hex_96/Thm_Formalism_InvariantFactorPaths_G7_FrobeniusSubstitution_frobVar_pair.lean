-- Prove2me | Theorems.hex_bd.hex_96.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_frobVar_pair
-- name    : Formalism.InvariantFactorPaths.G7.FrobeniusSubstitution.frobVar_pair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T10:11:37.175773+00:00
-- url     : https://prove2.me/theorems/bd96c142-22d0-43aa-8642-49c51bf0cabd
-- title:
--   Frobenius Substitution: frob Var pair
-- statement:
--   The Frobenius Substitution construction uses the frob Var pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/PartialCoboundaryLinear.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/PartialCoboundaryLinear.lean#L76-L84

import Mathlib
import Definitions.hex_6e.hex_98.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FirstDeriv
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_b3.hex_c7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LocalComponentGL
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_97.hex_7a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_PartialCoboundaryLinear
import Theorems.hex_4b.hex_e2.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_PhiH_apply
import Theorems.hex_f3.hex_6c.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_C
import Theorems.hex_73.hex_2f.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_add
import Theorems.hex_af.hex_69.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_mul
import Theorems.hex_b9.hex_b6.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_neg
import Theorems.hex_06.hex_49.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_bd_sub
import Theorems.hex_35.hex_4b.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_frob_congr
import Theorems.hex_a6.hex_83.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_int_mul
import Theorems.hex_e0.hex_da.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_int_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open DworkIntegrality (Bd bd_add bd_sub bd_neg bd_mul bd_C int_mul int_pow frob_congr PhiH PhiH_apply)
open Formalism.InvariantFactorPaths.G7.FrobeniusSubstitution
variable {K : Type} [Field K]

theorem Formalism.InvariantFactorPaths.G7.FrobeniusSubstitution.frobVar_pair {κ : Type} {p : ℕ} (hp : p ≠ 0) {u v : MvPowerSeries κ K}
    (h : MvPowerSeries.HasSubst ![u, v]) (H : MvPowerSeries (Fin 2) K) :
    frobVar p (MvPowerSeries.subst ![u, v] H) =
      MvPowerSeries.subst ![frobVar p u, frobVar p v] H := by sorry
