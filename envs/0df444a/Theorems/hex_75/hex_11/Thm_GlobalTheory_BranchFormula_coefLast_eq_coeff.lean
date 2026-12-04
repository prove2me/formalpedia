-- Prove2me | Theorems.hex_75.hex_11.Thm_GlobalTheory_BranchFormula_coefLast_eq_coeff
-- name    : GlobalTheory.BranchFormula.coefLast_eq_coeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:23:43.877857+00:00
-- url     : https://prove2.me/theorems/75111f24-5f91-5f04-963b-a8d0280fb1cd
-- title:
--   Branch Formula: coef Last eq coeff
-- statement:
--   The Branch Formula construction uses the coef Last eq coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L74-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L74-L112

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable (K : Type) [Field K] (ι : Type) {N n : ℕ} (hN : N = n + 1)

theorem GlobalTheory.BranchFormula.coefLast_eq_coeff [Fintype ι] (b : ι → Fin n → ℕ) (F : Pol K ι N) :
    coefLast hN b F = coeff (expOf b) (splitLast K ι hN F) := by sorry
