-- Prove2me | Theorems.hex_8f.hex_e5.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_arc_realAd__90f46661b393
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_arc_realAd__90f46661b393
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:03:19.602209+00:00
-- url     : https://prove2.me/theorems/8fe5b8cc-1d4a-5901-9b1f-03dfa2650c65
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP arc real Ad  90f46661b393: P2 M Positivity Theory Siegel Weil Formula KFP arc real Ad  90f46661b393
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP arc real Ad  90f46661b393 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP arc real Ad  90f46661b393 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/FinRealAdSmul.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/FinRealAdSmul.lean#L50-L55

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_0e.hex_38.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinRealAdSmul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_arc_realAd__90f46661b393 (R : RD d) (t : ℝ) (X : Mx F E d.m d.n) : arc R (realAd F t • X) = t • arc R X := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«arc_realAd'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_arc_realAd__90f46661b393
