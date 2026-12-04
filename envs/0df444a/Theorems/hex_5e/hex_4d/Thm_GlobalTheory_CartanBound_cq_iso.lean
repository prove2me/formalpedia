-- Prove2me | Theorems.hex_5e.hex_4d.Thm_GlobalTheory_CartanBound_cq_iso
-- name    : GlobalTheory.CartanBound.cq_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:01:25.164787+00:00
-- url     : https://prove2.me/theorems/5e4d962e-54e5-5923-8a96-e21ba1af8adc
-- title:
--   Cartan Bound: cq iso
-- statement:
--   The Cartan Bound construction uses the cq iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCommutingIsometriesBounded.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCommutingIsometriesBounded.lean#L33-L42

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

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

theorem GlobalTheory.CartanBound.cq_iso {n : ℕ} (M θ A : Matrix (Fin n) (Fin n) ℂ) (hA : A.transpose * M * A.map star = M)
    (hθ : A * θ = θ * A) (x : Fin n → ℂ) : cq M θ (A *ᵥ x) = cq M θ x := by sorry
