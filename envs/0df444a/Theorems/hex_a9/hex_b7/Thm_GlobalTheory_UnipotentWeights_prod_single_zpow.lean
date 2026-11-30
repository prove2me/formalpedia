-- Prove2me | Theorems.hex_a9.hex_b7.Thm_GlobalTheory_UnipotentWeights_prod_single_zpow
-- name    : GlobalTheory.UnipotentWeights.prod_single_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:09:54.592242+00:00
-- url     : https://prove2.me/theorems/a9b7dcf2-dfb3-47f4-bd04-00a1c3d2f7da
-- title:
--   Unipotent Weights: prod single zpow
-- statement:
--   The Unipotent Weights construction uses the prod single zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TransvectionWeightVecExpansion.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TransvectionWeightVecExpansion.lean#L49-L54

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_34.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialRepTransvectionEntries
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransvectionWeightVecExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.UnipotentWeights

theorem GlobalTheory.UnipotentWeights.prod_single_zpow {n : ℕ} (d : Fin n → ℂ) (i : Fin n) :
    ∏ l, d l ^ ((Pi.single i (1 : ℤ) : Fin n → ℤ) l) = d i := by sorry
