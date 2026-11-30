-- Prove2me | Theorems.hex_6c.hex_a0.Thm_GlobalTheory_KummerAlg_act_gen
-- name    : GlobalTheory.KummerAlg.act_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:45.600484+00:00
-- url     : https://prove2.me/theorems/6ca0831b-12f3-52a2-9c67-db251a59f451
-- title:
--   Kummer Alg: act gen
-- statement:
--   The Kummer Alg construction uses the act gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapEqMk.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapEqMk.lean#L130-L132

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerAlg
open MvPolynomial
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {q : ℕ}
variable (φ : MultilinearMap B (fun _ : Fin q => L) B)

theorem GlobalTheory.KummerAlg.act_gen [NeZero q] (ζ : B) (hζ : ζ ^ q = 1) (g : ZMod q) (ℓ : L) :
    act φ ζ hζ (Multiplicative.ofAdd g) (gen φ ℓ) = ζ ^ g.val • gen φ ℓ := by sorry
