-- Prove2me | Theorems.hex_b2.hex_b7.Thm_GlobalTheory_MomLem8_ev_col
-- name    : GlobalTheory.MomLem8.ev_col
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:54:44.644521+00:00
-- url     : https://prove2.me/theorems/b2b7875c-22b2-5cba-baaf-b73dfe2ea8bd
-- title:
--   Mom Lem8: ev col
-- statement:
--   The Mom Lem8 construction uses the ev col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorMomentWeighted.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorMomentWeighted.lean#L14-L30

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_20.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSqIntegralInnerWeightLeStatement
import Definitions.hex_28.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentTransferStatement
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNormSqHermTranslatesOrthonormalStatement
import Definitions.hex_19.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrepDiscreteSeriesSum
import Definitions.hex_b3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.MomLem8

theorem GlobalTheory.MomLem8.ev_col {k r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℂ) (hH : Γᴴ = Γ)
    (h2 : Γ * Γ = 1) (R : BranchingSupport.Rep k r) (x : ι → R.H) (e : ι) :
    ev Γ R (fun c => Γ c e) x = x e := by sorry
