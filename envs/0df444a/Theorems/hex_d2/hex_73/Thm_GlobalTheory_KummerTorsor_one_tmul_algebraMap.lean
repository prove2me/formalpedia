-- Prove2me | Theorems.hex_d2.hex_73.Thm_GlobalTheory_KummerTorsor_one_tmul_algebraMap
-- name    : GlobalTheory.KummerTorsor.one_tmul_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:14:46.730808+00:00
-- url     : https://prove2.me/theorems/d2739f57-a3d3-5d57-a175-5bbf6326b8f8
-- title:
--   Kummer Torsor: one tmul algebra Map
-- statement:
--   The Kummer Torsor construction uses the one tmul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L47-L50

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

theorem GlobalTheory.KummerTorsor.one_tmul_algebraMap (r : B) :
    (1 : Alg φ) ⊗ₜ[B] algebraMap B (Alg φ) r = algebraMap B (Alg φ ⊗[B] Alg φ) r := by sorry
