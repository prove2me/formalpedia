-- Prove2me | Theorems.hex_cd.hex_1b.Thm_GlobalTheory_MeanTop_DividedSlope_adj_ge
-- name    : GlobalTheory.MeanTop.DividedSlope.adj_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:56:29.373829+00:00
-- url     : https://prove2.me/theorems/cd1b3b1a-1971-5722-9776-dd1507379f9d
-- title:
--   Divided Slope: adj ge
-- statement:
--   The Divided Slope construction uses the adj ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosDividedSlopeWeightsBaseHeight.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosDividedSlopeWeightsBaseHeight.lean#L54-L70

import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_b2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizes
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightGapsBlockAndBarStatement
import Definitions.hex_86.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDivisionL1BoundStatement
import Definitions.hex_1d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDividedSlopeWeightsBaseHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField GlobalTheory.MeanTop
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.DividedSlope
variable {ι : Type} [Fintype ι] {N : ℕ} (W : Wts ι N)

theorem GlobalTheory.MeanTop.DividedSlope.adj_ge (hW : W.Hyp) (hD : W.IsDiv) (τ : ι) (a b : Fin N) (hab : (b : ℕ) = a + 1) (hb : W.p ≤ (b : ℕ)) :
    W.g ≤ reWt W.u' τ a - reWt W.u' τ b := by sorry
