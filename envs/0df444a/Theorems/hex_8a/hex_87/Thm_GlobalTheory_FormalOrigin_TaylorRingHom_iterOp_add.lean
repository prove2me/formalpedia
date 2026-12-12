-- Prove2me | Theorems.hex_8a.hex_87.Thm_GlobalTheory_FormalOrigin_TaylorRingHom_iterOp_add
-- name    : GlobalTheory.FormalOrigin.TaylorRingHom.iterOp_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:20:33.573722+00:00
-- url     : https://prove2.me/theorems/8a871cf2-e134-57c6-a3cf-d46bdd26b679
-- title:
--   Taylor Ring Hom: iter Op add
-- statement:
--   The Taylor Ring Hom construction uses the iter Op add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorIsRingHom.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorIsRingHom.lean#L137-L140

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

theorem GlobalTheory.FormalOrigin.TaylorRingHom.iterOp_add {A : Type} [CommRing A] {n : ℕ} (ds : Fin n → Derivation ℤ A A) (α : Fin n →₀ ℕ) (f g : A) :
    iterOp (fun i => ⇑(ds i)) α (f + g) = iterOp (fun i => ⇑(ds i)) α f + iterOp (fun i => ⇑(ds i)) α g := by sorry
