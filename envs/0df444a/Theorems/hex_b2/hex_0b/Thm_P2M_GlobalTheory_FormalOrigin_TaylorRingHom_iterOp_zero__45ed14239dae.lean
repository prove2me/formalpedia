-- Prove2me | Theorems.hex_b2.hex_0b.Thm_P2M_GlobalTheory_FormalOrigin_TaylorRingHom_iterOp_zero__45ed14239dae
-- name    : P2M_GlobalTheory_FormalOrigin_TaylorRingHom_iterOp_zero__45ed14239dae
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:21:20.748636+00:00
-- url     : https://prove2.me/theorems/b20bda41-8470-5ec1-a78e-02c787a15f8e
-- title:
--   P2 M Global Theory Formal Origin Taylor Ring Hom iter Op zero  45ed14239dae: P2 M Global Theory Formal Origin Taylor Ring Hom iter Op zero  45ed14239dae
-- statement:
--   The P2 M Global Theory Formal Origin Taylor Ring Hom iter Op zero  45ed14239dae construction uses the P2 M Global Theory Formal Origin Taylor Ring Hom iter Op zero  45ed14239dae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorIsRingHom.lean#L142-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorIsRingHom.lean#L142-L145

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_bf.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationEqIteratePrimeCharP
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
noncomputable section
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.TaylorRingHom
open Finset

theorem P2M_GlobalTheory_FormalOrigin_TaylorRingHom_iterOp_zero__45ed14239dae {A : Type} [CommRing A] {n : ℕ} (ds : Fin n → Derivation ℤ A A) (α : Fin n →₀ ℕ) :
    iterOp (fun i => ⇑(ds i)) α 0 = 0 := by sorry

alias «GlobalTheory».«FormalOrigin».«TaylorRingHom».«iterOp_zero'» := P2M_GlobalTheory_FormalOrigin_TaylorRingHom_iterOp_zero__45ed14239dae
