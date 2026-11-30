-- Prove2me | Theorems.hex_8e.hex_a1.Thm_Formalism_InvariantFactorPaths_G7_ETerm_shiftPoly_lowPoly
-- name    : Formalism.InvariantFactorPaths.G7.ETerm.shiftPoly_lowPoly
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:30:17.008662+00:00
-- url     : https://prove2.me/theorems/8ea1f46f-155a-4461-b5df-0d16ebebd3ee
-- title:
--   ETerm: shift Poly low Poly
-- statement:
--   The ETerm construction uses the shift Poly low Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormNatCastLeOfDvd.lean#L137-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/NormNatCastLeOfDvd.lean#L137-L147

import Mathlib
import Definitions.hex_b9.hex_c5.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementE
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_b4.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_NormNatCastLeOfDvd
import Theorems.hex_27.hex_6a.Thm_Formalism_DworkPowerSeriesWeights_jetPair_C_mul_right
import Theorems.hex_71.hex_17.Thm_Formalism_DworkPowerSeriesWeights_jetPair_eq_sum
import Theorems.hex_61.hex_ee.Thm_Formalism_DworkPowerSeriesWeights_jetPair_sum_right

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
open Formalism.InvariantFactorPaths.G7.ETerm
open Formalism.DworkPowerSeriesWeights (Integral jetPair mfact jetPair_eq_sum jetPair_C_mul_right jetPair_sum_right)
variable {K Tp Lw : Type} [Field K]
variable {κ : Type} [Fintype κ]

theorem Formalism.InvariantFactorPaths.G7.ETerm.shiftPoly_lowPoly (b : κ → Lw → K) (Q : MvPolynomial Lw K) :
    shiftPoly (ext0 (Tp := Tp) b) (lowPoly Q) =
      MvPolynomial.map (MvPolynomial.rename (Sum.inr : Lw → Tp ⊕ Lw) :
        MvPolynomial Lw K →ₐ[K] MvPolynomial (Tp ⊕ Lw) K).toRingHom (shiftPoly b Q) := by sorry
