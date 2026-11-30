-- Prove2me | Theorems.hex_82.hex_5c.Thm_UpperTheory_Reformulated_B_SpecialLinearTensor_sl_tprod
-- name    : UpperTheory.Reformulated.B.SpecialLinearTensor.sl_tprod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:22:27.837646+00:00
-- url     : https://prove2.me/theorems/825c42b0-726f-5399-b351-4e79a859677d
-- title:
--   Special Linear Tensor: sl tprod
-- statement:
--   The Special Linear Tensor construction uses the sl tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpecialLinearTensor.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpecialLinearTensor.lean#L17-L24

import Mathlib
import Definitions.hex_9a.hex_92.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialLinearMap
import Definitions.hex_75.hex_6a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialLinearTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.SpecialLinearTensor.sl_tprod :
    ∀ {I : Type} [inst : Fintype I] [dI : DecidableEq I] {W : I → Type} [inst_1 : (i : I) → AddCommGroup (W i)]
      [inst_2 : (i : I) → _root_.Module ℂ (W i)] (v : I) (f : (i : I) → Module.Dual ℂ (W i)) (m : (i : I) → W i),
      (UpperTheory.Reformulated.B.SpecialLinearTensor.sl v f : (PiTensorProduct ℂ fun (i : I) ↦ W i) → W v)
          ((PiTensorProduct.tprod ℂ : ((i : I) → W i) → PiTensorProduct ℂ fun (i : I) ↦ W i) m) =
        (∏ i ∈ Finset.univ.erase v, (f i : W i → ℂ) (m i)) • m v := by sorry
