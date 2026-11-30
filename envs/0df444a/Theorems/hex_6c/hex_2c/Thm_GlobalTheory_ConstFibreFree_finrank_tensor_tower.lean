-- Prove2me | Theorems.hex_6c.hex_2c.Thm_GlobalTheory_ConstFibreFree_finrank_tensor_tower
-- name    : GlobalTheory.ConstFibreFree.finrank_tensor_tower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:30:20.902168+00:00
-- url     : https://prove2.me/theorems/6c2cbdaa-c281-4a85-afeb-c73f73c3475b
-- title:
--   Const Fibre Free: finrank tensor tower
-- statement:
--   The Const Fibre Free construction uses the finrank tensor tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRankAtStalkOfConstFibreDim.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRankAtStalkOfConstFibreDim.lean#L12-L17

import Mathlib
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_f3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRankAtStalkOfConstFibreDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConstFibreFree

theorem GlobalTheory.ConstFibreFree.finrank_tensor_tower (O k K M : Type) [CommRing O] [Field k] [Field K] [Algebra O k]
    [Algebra O K] [Algebra k K] [IsScalarTower O k K] [AddCommGroup M] [Module O M]
    [Module.Finite O M] :
    Module.finrank K (K ⊗[O] M) = Module.finrank k (k ⊗[O] M) := by sorry
