-- Prove2me | Theorems.hex_c0.hex_3b.Thm_GlobalTheory_KummerTorsor_ext_gen
-- name    : GlobalTheory.KummerTorsor.ext_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:18.624909+00:00
-- url     : https://prove2.me/theorems/c03b7f4b-2cd0-473d-b004-370cd8093827
-- title:
--   Kummer Torsor: ext gen
-- statement:
--   The Kummer Torsor construction uses the ext gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L143-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L143-L170

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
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
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)

theorem GlobalTheory.KummerTorsor.ext_gen (ζ : B) (hζ : ζ ^ (n + 1) = 1) (g : Multiplicative (ZMod (n + 1)))
    (X : Alg φ ⊗[B] Alg φ)
    (hX : ∀ ℓ, X * ((1 : Alg φ) ⊗ₜ[B] gen φ ℓ) = X * (act φ ζ hζ g (gen φ ℓ) ⊗ₜ[B] (1 : Alg φ)))
    (b : Alg φ) : X * ((1 : Alg φ) ⊗ₜ[B] b) = X * (act φ ζ hζ g b ⊗ₜ[B] (1 : Alg φ)) := by sorry
