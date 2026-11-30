-- Prove2me | Theorems.hex_c3.hex_69.Thm_GlobalTheory_AlgWtHW_LowerTransv_prod_zpow_shiftWt
-- name    : GlobalTheory.AlgWtHW.LowerTransv.prod_zpow_shiftWt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:52:38.416078+00:00
-- url     : https://prove2.me/theorems/c369792f-3c18-4898-9ade-fd7991a7212a
-- title:
--   Lower Transv: prod zpow shift Wt
-- statement:
--   The Lower Transv construction uses the prod zpow shift Wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowerTransvectionMulVecMemSpanWeightVectorsDomin.lean#L111-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowerTransvectionMulVecMemSpanWeightVectorsDomin.lean#L111-L122

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_a4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTransvectionMulVecMemSpanWeightVectorsDomin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
noncomputable section
open GlobalTheory GlobalTheory.AlgWtHW GlobalTheory.AlgWtHW.LowerTransv
open Polynomial

theorem GlobalTheory.AlgWtHW.LowerTransv.prod_zpow_shiftWt {n : ℕ} (d : Fin n → ℂ) (hd : ∀ m, d m ≠ 0) (ν : Fin n → ℤ)
    (i j : Fin n) (k : ℕ) :
    ∏ m, d m ^ (shiftWt ν i j k m) = (∏ m, d m ^ ν m) * (d i / d j) ^ k := by sorry
