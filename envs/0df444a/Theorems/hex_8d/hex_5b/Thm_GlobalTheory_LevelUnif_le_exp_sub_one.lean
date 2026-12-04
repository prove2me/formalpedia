-- Prove2me | Theorems.hex_8d.hex_5b.Thm_GlobalTheory_LevelUnif_le_exp_sub_one
-- name    : GlobalTheory.LevelUnif.le_exp_sub_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:37:54.556176+00:00
-- url     : https://prove2.me/theorems/8d5b4d70-6b05-53ff-9b62-99dbf4b1db12
-- title:
--   Level Unif: le exp sub one
-- statement:
--   The Level Unif construction uses the le exp sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelPrimeDvdOfAdicValuationLtOne.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelPrimeDvdOfAdicValuationLtOne.lean#L12-L19

import Mathlib
import Definitions.hex_20.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeUnramifiedUniformizer
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDvdOfAdicValuationLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelUnif
open GlobalTheory.LevelHecke

theorem GlobalTheory.LevelUnif.le_exp_sub_one {x : WithZero (Multiplicative ℤ)} {n : ℤ} (h : x < WithZero.exp n) :
    x ≤ WithZero.exp (n - 1) := by sorry
