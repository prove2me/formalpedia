-- Prove2me | Theorems.hex_d3.hex_9f.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_continuous_th__fa49baec2056
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_continuous_th__fa49baec2056
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:00:13.482952+00:00
-- url     : https://prove2.me/theorems/d39f2d21-4bf5-5a8b-b471-1f187c0c80cf
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 continuous th  fa49baec2056: P2 M Positivity Theory Siegel Weil Formula Act C5 continuous th  fa49baec2056
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 continuous th  fa49baec2056 construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 continuous th  fa49baec2056 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/CountableCrat.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/CountableCrat.lean#L20-L21

import Definitions.hex_19.hex_48.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_SectionSumIntegralExpand
import Definitions.hex_a1.hex_76.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_NonLagrangianCosetsBijection
import Definitions.hex_3a.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FirstChernHodgeTateFacts
import Definitions.hex_fe.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_ContinuousChr
import Definitions.hex_b6.hex_a9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_CountableCrat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (R : RD d) (L : LD d)
variable {R L}

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_continuous_th__fa49baec2056 (T' : nF σ L.Y L.b) : Continuous fun β : nA σ L.Y L.b => th' (d := d) T' β := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«continuous_th'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_continuous_th__fa49baec2056
