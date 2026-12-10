-- Prove2me | Theorems.hex_58.hex_7c.Thm_GlobalTheory_FreeBallAt_opNormLe_of_ball
-- name    : GlobalTheory.FreeBallAt.opNormLe_of_ball
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:04:46.677264+00:00
-- url     : https://prove2.me/theorems/587c1e8b-b1db-56d3-bce5-aa9090dfb999
-- title:
--   Free Ball At: op Norm Le of ball
-- statement:
--   The Free Ball At construction uses the op Norm Le of ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeBallNoContractionUnitaryUpperLevel.lean#L27-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FreeBallNoContractionUnitaryUpperLevel.lean#L27-L52

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddLeLminorSq
import Definitions.hex_94.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnipotentUnitaryElementIsOneProofStatement
import Definitions.hex_a4.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfA
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeBallNoContractionUnitaryUpperLevel
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.FreeBallAt
open GlobalTheory.Up GlobalTheory.Up.BallExPf
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.FreeBallAt.opNormLe_of_ball (hr : 0 < r) (X : Data E r) {x0 z1 : Frame X.Ψ r} {γ : GL (Fin r) E}
    (h0 : IsOrth X x0) (h1 : IsOrth X z1) (h2 : IsOrth X (lact γ z1))
    (hlt : rhX X x0 z1 < 1 / (49 * (r : ℝ) ^ 2))
    (hlt2 : rhX X x0 (lact γ z1) < 1 / (49 * (r : ℝ) ^ 2)) (τ : X.Ψ) :
    GlobalTheory.IndefiniteRowSideFullHecke.SmallUnipotentElements.OpNormLe X x0 τ (γ : Matrix (Fin r) (Fin r) E) (Real.exp (1 / (3 * (r : ℝ)))) := by sorry
