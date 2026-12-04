-- Prove2me | Theorems.hex_d2.hex_a3.Thm_P2M_PositivityTheory_SiegelWeilFormula_KSplitA_cw_mul__e7d7374fb0de
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KSplitA_cw_mul__e7d7374fb0de
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:13:36.866486+00:00
-- url     : https://prove2.me/theorems/d2a31f16-429f-523e-b170-806b21aa7882
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KSplit A cw mul  e7d7374fb0de: P2 M Positivity Theory Siegel Weil Formula KSplit A cw mul  e7d7374fb0de
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KSplit A cw mul  e7d7374fb0de construction uses the P2 M Positivity Theory Siegel Weil Formula KSplit A cw mul  e7d7374fb0de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaSplitting/GIinvA.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaSplitting/GIinvA.lean#L79-L81

import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_84.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_ActUDiagMonomial
import Definitions.hex_51.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_GIinvA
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
open scoped TensorProduct NNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.KSplit
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSplitA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KSplitA_cw_mul__e7d7374fb0de (d : SD σ) (w : InfinitePlace F) {p q r : Type} [Fintype q] (A : Matrix p q (AE F E))
    (B : Matrix q r (AE F E)) : d.cw w (A * B) = d.cw w A * d.cw w B := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KSplitA».«cw_mul'» := P2M_PositivityTheory_SiegelWeilFormula_KSplitA_cw_mul__e7d7374fb0de
