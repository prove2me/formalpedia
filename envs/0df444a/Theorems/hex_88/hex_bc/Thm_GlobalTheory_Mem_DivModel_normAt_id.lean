-- Prove2me | Theorems.hex_88.hex_bc.Thm_GlobalTheory_Mem_DivModel_normAt_id
-- name    : GlobalTheory.Mem.DivModel.normAt_id
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:49.45942+00:00
-- url     : https://prove2.me/theorems/88bcb89d-c8cf-50ee-b037-47ec5a922c9f
-- title:
--   Div Model: norm At id
-- statement:
--   The Div Model construction uses the norm At id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L194-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L194-L201

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.Mem.DivModel.normAt_id (e : K →+* ℂ) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}
    (c : OrthonormalBasis (Fin n) ℂ W) (x : Fin n → K) :
    Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin n)) (fun _ => 1) (InfinitePlace.mk e) x = ‖coord e c x‖ := by sorry
