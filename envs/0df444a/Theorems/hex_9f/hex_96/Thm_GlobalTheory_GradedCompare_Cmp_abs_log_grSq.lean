-- Prove2me | Theorems.hex_9f.hex_96.Thm_GlobalTheory_GradedCompare_Cmp_abs_log_grSq
-- name    : GlobalTheory.GradedCompare.Cmp.abs_log_grSq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:40:41.988486+00:00
-- url     : https://prove2.me/theorems/9f96cc3e-a933-52a0-8ae5-4e581ab04f3c
-- title:
--   Cmp: abs log gr Sq
-- statement:
--   The Cmp construction uses the abs log gr Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLnRatioMetLe.lean#L124-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLnRatioMetLe.lean#L124-L150

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLnRatioMetLe
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedCompare
open Matrix GlobalTheory.GradedNorm GlobalTheory.LieMet ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder
variable {n : ℕ}

theorem GlobalTheory.GradedCompare.Cmp.abs_log_grSq {m : ℝ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : Cmp m A B) (hA : A.PosDef) (hB : B.PosDef)
    (hm : 1 ≤ m) (i : Fin n) :
    |Real.log (grSq A i) - Real.log (grSq B i)| ≤ 2 * n * Real.log m := by sorry
