-- Prove2me | Theorems.hex_89.hex_73.Thm_GlobalTheory_FormalOrigin_TaylorRingHom_iterOp_succ
-- name    : GlobalTheory.FormalOrigin.TaylorRingHom.iterOp_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:12:07.819688+00:00
-- url     : https://prove2.me/theorems/8973dbb6-6818-5a79-8ac9-caea61a1b399
-- title:
--   Taylor Ring Hom: iter Op succ
-- statement:
--   The Taylor Ring Hom construction uses the iter Op succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorIsRingHom.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorIsRingHom.lean#L10-L14

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_bf.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationEqIteratePrimeCharP
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHom
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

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

theorem GlobalTheory.FormalOrigin.TaylorRingHom.iterOp_succ {A : Type} {n : ℕ} (ds : Fin (n+1) → A → A) (α : Fin (n+1) →₀ ℕ) (f : A) :
    iterOp ds α f = (ds 0)^[α 0] (iterOp (fun i => ds i.succ) α.tail f) := by sorry
