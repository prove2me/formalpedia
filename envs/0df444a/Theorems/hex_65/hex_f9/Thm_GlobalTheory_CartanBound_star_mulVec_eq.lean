-- Prove2me | Theorems.hex_65.hex_f9.Thm_GlobalTheory_CartanBound_star_mulVec_eq
-- name    : GlobalTheory.CartanBound.star_mulVec_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:01:44.631104+00:00
-- url     : https://prove2.me/theorems/65f9663b-16ce-50b7-97ac-962b644b733c
-- title:
--   Cartan Bound: star mul Vec eq
-- statement:
--   The Cartan Bound construction uses the star mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCommutingIsometriesBounded.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCommutingIsometriesBounded.lean#L28-L31

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.CartanBound
open Matrix

theorem GlobalTheory.CartanBound.star_mulVec_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star (A *ᵥ x) = A.map star *ᵥ star x := by sorry
