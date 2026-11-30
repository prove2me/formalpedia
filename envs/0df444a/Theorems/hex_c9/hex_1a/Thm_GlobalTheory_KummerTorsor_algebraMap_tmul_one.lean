-- Prove2me | Theorems.hex_c9.hex_1a.Thm_GlobalTheory_KummerTorsor_algebraMap_tmul_one
-- name    : GlobalTheory.KummerTorsor.algebraMap_tmul_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:14:38.415285+00:00
-- url     : https://prove2.me/theorems/c91a4547-8f93-4184-904e-74c64c9526b6
-- title:
--   Kummer Torsor: algebra Map tmul one
-- statement:
--   The Kummer Torsor construction uses the algebra Map tmul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L52-L55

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

theorem GlobalTheory.KummerTorsor.algebraMap_tmul_one (r : B) :
    algebraMap B (Alg φ) r ⊗ₜ[B] (1 : Alg φ) = algebraMap B (Alg φ ⊗[B] Alg φ) r := by sorry
