-- Prove2me | Theorems.hex_d8.hex_1f.Thm_P2M_GlobalTheory_SwapRule_comm_map__5faa1d3c6bfd
-- name    : P2M_GlobalTheory_SwapRule_comm_map__5faa1d3c6bfd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:51:25.728867+00:00
-- url     : https://prove2.me/theorems/d81f19d7-953b-5562-9a2f-9407f27f8810
-- title:
--   P2 M Global Theory Swap Rule comm map  5faa1d3c6bfd: P2 M Global Theory Swap Rule comm map  5faa1d3c6bfd
-- statement:
--   The P2 M Global Theory Swap Rule comm map  5faa1d3c6bfd construction uses the P2 M Global Theory Swap Rule comm map  5faa1d3c6bfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaRuleExchangePairMembers.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealThetaRuleExchangePairMembers.lean#L32-L40

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
import Definitions.hex_2f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.SwapRule
open MvPolynomial
local notation "FP" => Formalism.BasicNotions.TH.Pol
variable {p q r s : ℕ}

theorem P2M_GlobalTheory_SwapRule_comm_map__5faa1d3c6bfd {V1 V2 W1 W2 : Type*} [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    [AddCommGroup W1] [Module ℂ W1] [AddCommGroup W2] [Module ℂ W2]
    (g : V1 →ₗ[ℂ] W1) (h : V2 →ₗ[ℂ] W2) (x : V1 ⊗[ℂ] V2) :
    TensorProduct.comm ℂ W1 W2 (TensorProduct.map g h x) =
      TensorProduct.map h g (TensorProduct.comm ℂ V1 V2 x) := by sorry

alias «GlobalTheory».«SwapRule».«comm_map'» := P2M_GlobalTheory_SwapRule_comm_map__5faa1d3c6bfd
