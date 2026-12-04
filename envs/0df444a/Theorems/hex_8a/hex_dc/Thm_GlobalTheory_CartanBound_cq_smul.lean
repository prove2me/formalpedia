-- Prove2me | Theorems.hex_8a.hex_dc.Thm_GlobalTheory_CartanBound_cq_smul
-- name    : GlobalTheory.CartanBound.cq_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:01:17.903171+00:00
-- url     : https://prove2.me/theorems/8adca4ce-cfa0-5e62-b111-027ae532ca3a
-- title:
--   Cartan Bound: cq smul
-- statement:
--   The Cartan Bound construction uses the cq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCommutingIsometriesBounded.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCommutingIsometriesBounded.lean#L18-L24

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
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

theorem GlobalTheory.CartanBound.cq_smul {n : ℕ} (M θ : Matrix (Fin n) (Fin n) ℂ) (r : ℝ) (x : Fin n → ℂ) :
    cq M θ ((r : ℂ) • x) = r ^ 2 * cq M θ x := by sorry
