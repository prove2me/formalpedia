-- Prove2me | Theorems.hex_a8.hex_d3.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_toJ
-- name    : Formalism.FourierDecayAlt.P.Qx6.IntQ.toJ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:18:17.740054+00:00
-- url     : https://prove2.me/theorems/a8d3ec33-dffa-484a-a776-0d5c987fc374
-- title:
--   Int Q: to J
-- statement:
--   The Int Q construction uses the to J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1210-L1213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean#L1210-L1213

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (ρ : V₀ →ₗ[ℂ] V₁) (VL : Submodule ℂ V₀) (J₀ : V₀)
variable {ρ VL J₀}

theorem Formalism.FourierDecayAlt.P.Qx6.IntQ.toJ {T : Module.End ℂ V₀} {T' : Module.End ℂ V₁} (h : IntQ ρ VL T T') (hJ : J₀ ∈ VL) :
    IntJ ρ VL J₀ T T' := by sorry
