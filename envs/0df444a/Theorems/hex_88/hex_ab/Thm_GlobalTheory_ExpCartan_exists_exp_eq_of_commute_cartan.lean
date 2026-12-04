-- Prove2me | Theorems.hex_88.hex_ab.Thm_GlobalTheory_ExpCartan_exists_exp_eq_of_commute_cartan
-- name    : GlobalTheory.ExpCartan.exists_exp_eq_of_commute_cartan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:53.173477+00:00
-- url     : https://prove2.me/theorems/88ab6aa3-1745-596f-9020-ba99dc7c2f6a
-- title:
--   Exp Cartan: exists exp eq of commute cartan
-- statement:
--   The Exp Cartan construction uses the exists exp eq of commute cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLieAlgebraExpEqOfCommuteCartanInvolution.lean#L25-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLieAlgebraExpEqOfCommuteCartanInvolution.lean#L25-L125

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_41.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieAlgebraExpEqOfCommuteCartanInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.ExpCartan
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem GlobalTheory.ExpCartan.exists_exp_eq_of_commute_cartan : ∀ {n : ℕ} {G C g : Matrix (Fin n) (Fin n) ℂ}, Gᴴ = G →
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsCartan Gᵀ C → gᴴ * G * g = G → Commute g C →
    ∃ Z : Matrix (Fin n) (Fin n) ℂ, Zᴴ * G + G * Z = 0 ∧ Commute Z C ∧ NormedSpace.exp Z = g := by sorry
