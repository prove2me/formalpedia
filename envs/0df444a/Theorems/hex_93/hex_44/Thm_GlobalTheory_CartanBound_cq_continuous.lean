-- Prove2me | Theorems.hex_93.hex_44.Thm_GlobalTheory_CartanBound_cq_continuous
-- name    : GlobalTheory.CartanBound.cq_continuous
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:12:42.008285+00:00
-- url     : https://prove2.me/theorems/9344f9a9-5d0b-533a-9ec5-b0fc72138da7
-- title:
--   Cartan Bound: cq continuous
-- statement:
--   The Cartan Bound construction uses the cq continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCommutingIsometriesBounded.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanCommutingIsometriesBounded.lean#L13-L16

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

theorem GlobalTheory.CartanBound.cq_continuous {n : ℕ} (M θ : Matrix (Fin n) (Fin n) ℂ) : Continuous (cq M θ) := by sorry
