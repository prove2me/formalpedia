-- Prove2me | Theorems.hex_a8.hex_3f.Thm_GlobalTheory_FactorDepthProd_constantCoeff_expAlong
-- name    : GlobalTheory.FactorDepthProd.constantCoeff_expAlong
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:12:37.479163+00:00
-- url     : https://prove2.me/theorems/a83f90fd-8d07-5ae8-a990-d7290de3684e
-- title:
--   Factor Depth Prod: constant Coeff exp Along
-- statement:
--   The Factor Depth Prod construction uses the constant Coeff exp Along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetProductDepthInChartEqSumFactorDepths.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetProductDepthInChartEqSumFactorDepths.lean#L20-L21

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_f9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumnsStatement
import Definitions.hex_a3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthRestrictColumnsStatement
import Definitions.hex_01.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetProductDepthInChartEqSumFactorDepths
import Theorems.hex_f1.hex_e8.Thm_GlobalTheory_FGDepth_constantCoeff_expAlong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.FactorDepthProd
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {κ : Type} [Fintype κ] {d : κ → ℕ}
  (G : ∀ b, LogFGL v (d b)) {ι : κ → Type} [∀ b, Fintype (ι b)] (u : ∀ b, ι b → Fin (d b) → C)
omit [Fintype κ]

theorem GlobalTheory.FactorDepthProd.constantCoeff_expAlong (x : Σ b, Fin (d b)) : constantCoeff (expAlong G u x) = 0 := by sorry
