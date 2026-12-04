-- Prove2me | Theorems.hex_d0.hex_29.Thm_GlobalTheory_BranchFormula_projVV_blockAct
-- name    : GlobalTheory.BranchFormula.projVV_blockAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:23:37.615154+00:00
-- url     : https://prove2.me/theorems/d029dbb6-8e42-52d4-96c1-58f641717f1b
-- title:
--   Branch Formula: proj VV block Act
-- statement:
--   The Branch Formula construction uses the proj VV block Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L188-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L188-L193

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
variable {K ι} [Fintype ι] [CharZero K]

theorem GlobalTheory.BranchFormula.projVV_blockAct (sg : ι → DomWeight n) (U : ι → Matrix (Fin n) (Fin n) K) (F : Pol K ι n) :
    (projVV sg (Formalism.GradedWeylDivisibility.blockAct K U F) : Pol K ι n) = Formalism.GradedWeylDivisibility.blockAct K U (projVV sg F : Pol K ι n) := by sorry
