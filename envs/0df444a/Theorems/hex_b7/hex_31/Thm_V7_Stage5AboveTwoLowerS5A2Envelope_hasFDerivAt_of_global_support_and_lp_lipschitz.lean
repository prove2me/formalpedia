-- Prove2me | Theorems.hex_b7.hex_31.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_hasFDerivAt_of_global_support_and_lp_lipschitz
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.hasFDerivAt_of_global_support_and_lp_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:52:35.578421+00:00
-- url     : https://prove2.me/theorems/b7319f2a-c37c-5fc3-957f-df68aac1e33e
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: has FDeriv At of global support and lp lipschitz
-- statement:
--   A globally supporting, locally Lipschitz vector field is the genuine
--   Fréchet derivative of its value function.  This is the specialized primal
--   Danskin replacement needed by the frozen construction.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/EnvelopeDerivative.lean#L40-L113
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/EnvelopeDerivative.lean#L40-L113

import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Asymptotics
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.hasFDerivAt_of_global_support_and_lp_lipschitz
    {p L : ℝ} (hp : 1 < p) (hL : 0 ≤ L)
    (f : Point d → ℝ) (g : Point d → Point d)
    (hsupport : ∀ x y,
      f x + O3.pairing (g x) (y - x) ≤ f y)
    (hlip : ∀ x y,
      lpNorm (conjugateExponent p) (g x - g y) ≤
        L * lpNorm p (x - y)) (x : Point d) :
    HasFDerivAt f (pairingCLM (g x)) x := by sorry
