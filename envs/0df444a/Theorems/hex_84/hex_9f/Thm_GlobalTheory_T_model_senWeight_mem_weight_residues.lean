-- Prove2me | Theorems.hex_84.hex_9f.Thm_GlobalTheory_T_model_senWeight_mem_weight_residues
-- name    : GlobalTheory.T.model_senWeight_mem_weight_residues
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:26.668621+00:00
-- url     : https://prove2.me/theorems/849f2aa3-388d-495d-b031-5f32ee1cb20c
-- title:
--   T: model sen Weight mem weight residues
-- statement:
--   The T construction uses the model sen Weight mem weight residues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelSenWeightMemWeightResiduesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelSenWeightMemWeightResiduesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_01.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSenWeightMemWeightResidues
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_fe.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSenWeightMemWeightResiduesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.model_senWeight_mem_weight_residues : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) (A : Ob k G) (N : Lats k n A.m), M.Model A N → ∀ i x, sen ((F.D A).γ i) (N i) x ≠ 0 → ∃ u ∈ Dt.Ut i, ((u - Dt.w i : ℤ) : k) = x := by sorry
