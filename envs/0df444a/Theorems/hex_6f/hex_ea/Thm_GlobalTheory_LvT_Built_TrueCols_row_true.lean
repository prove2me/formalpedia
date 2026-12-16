-- Prove2me | Theorems.hex_6f.hex_ea.Thm_GlobalTheory_LvT_Built_TrueCols_row_true
-- name    : GlobalTheory.LvT.Built.TrueCols.row_true
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:50:39.060714+00:00
-- url     : https://prove2.me/theorems/6fea7d25-5da9-5a4d-a9e7-f4fad2fa8332
-- title:
--   True Cols: row true
-- statement:
--   The True Cols construction uses the row true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrueColumnsRowSharpBounds.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrueColumnsRowSharpBounds.lean#L36-L50

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SharpBoundStabilityLatticeColumnChain
import Definitions.hex_a6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ColumnWeightTwisted
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FivePointLawsTrueChainsStatement
import Definitions.hex_ec.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainInitialLatticeCompatibleTrueColumnsStatement
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueColumnsRowSharpBounds
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_49.hex_b1.Thm_GlobalTheory_MomPlace_places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueCols
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X}

theorem GlobalTheory.LvT.Built.TrueCols.row_true : ∀ (B : GlobalTheory.Mem.Base) (X : PreX B.toPre) (I : TC B X), I.Ok → I.JetsIn → GlobalTheory.LvT.WtSign.BaseSigns B →
    ∀ (l : I.Laws) (l0 : I.Law0 l) (Z : TC.Later B (I.cols l)) (Dx : DivX (I.rec7 l Z)) (u : (I.rec7 l Z).what₂.Word),
      Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp (I.rec7 l Z) u ∧ ∀ w : (I.rec7 l Z).what₂.places.Pl,
        (I.rec7 l Z).what₂.places.resChar w = ((I.rec7 l Z).mem u).A.T → ∀ μ, Formalism.MainNotions.LocalQuadraticParts.UsedT (I.rec7 l Z) μ →
        μ ≠ (I.rec7 l Z).what₂.mu0 → (I.rec7 l Z).what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Nlam (I.rec7 l Z) u w,
        Formalism.MainNotions.WeilJacquetShalikaLaw.ColGeTw (I.tw l l0 Z) u μ w x (-(((I.rec7 l Z).R.m : ℝ) * EatT (I.rec7 l Z) u w)) := by sorry
