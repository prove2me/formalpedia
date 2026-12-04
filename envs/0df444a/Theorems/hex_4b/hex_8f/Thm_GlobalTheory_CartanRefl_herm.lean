-- Prove2me | Theorems.hex_4b.hex_8f.Thm_GlobalTheory_CartanRefl_herm
-- name    : GlobalTheory.CartanRefl.herm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:33:23.355155+00:00
-- url     : https://prove2.me/theorems/4b8f6c96-f1de-5369-816e-6200428ef691
-- title:
--   Cartan Refl: herm
-- statement:
--   The Cartan Refl construction uses the herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCompatibleTransitive.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCompatibleTransitive.lean#L13-L19

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_12.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCompatibleTransitive
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.CartanRefl
open Matrix
variable {n : ℕ}

theorem GlobalTheory.CartanRefl.herm {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.map star = Mᵀ) (x y : Fin n → ℂ) :
    star (x ⬝ᵥ M *ᵥ star y) = y ⬝ᵥ M *ᵥ star x := by sorry
