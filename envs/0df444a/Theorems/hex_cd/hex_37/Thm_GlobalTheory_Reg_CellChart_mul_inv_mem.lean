-- Prove2me | Theorems.hex_cd.hex_37.Thm_GlobalTheory_Reg_CellChart_mul_inv_mem
-- name    : GlobalTheory.Reg.CellChart.mul_inv_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:02:41.360812+00:00
-- url     : https://prove2.me/theorems/cd37eabc-dae9-4839-8c6e-cf351050c081
-- title:
--   Cell Chart: mul inv mem
-- statement:
--   The Cell Chart construction uses the mul inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFractionField.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFractionField.lean#L51-L60

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
import Definitions.hex_c7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart

theorem GlobalTheory.Reg.CellChart.mul_inv_mem {K F : Type} [Field K] [Field F] [Algebra K F] (R : Subalgebra K F) {n r : ℕ}
    (C : Matrix (Fin n) (Fin r) F) (D : Matrix (Fin r) (Fin r) F) (hC : ∀ i j, C i j ∈ R) (hD : ∀ i j, D i j ∈ R)
    (hd : D.det⁻¹ ∈ R) (i : Fin n) (j : Fin r) : (C * D⁻¹) i j ∈ R := by sorry
