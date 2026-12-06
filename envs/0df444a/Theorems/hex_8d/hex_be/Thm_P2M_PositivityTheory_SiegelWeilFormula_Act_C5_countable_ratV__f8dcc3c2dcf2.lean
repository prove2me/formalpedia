-- Prove2me | Theorems.hex_8d.hex_be.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_countable_ratV__f8dcc3c2dcf2
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_countable_ratV__f8dcc3c2dcf2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:58:34.449753+00:00
-- url     : https://prove2.me/theorems/8dbe4fef-124a-51f3-9109-104211600fba
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 countable rat V  f8dcc3c2dcf2: P2 M Positivity Theory Siegel Weil Formula Act C5 countable rat V  f8dcc3c2dcf2
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 countable rat V  f8dcc3c2dcf2 construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 countable rat V  f8dcc3c2dcf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/UnfoldingIntegral.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/UnfoldingIntegral.lean#L32-L37

import Definitions.hex_19.hex_48.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_SectionSumIntegralExpand
import Definitions.hex_7d.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_MeasurableSh
import Definitions.hex_ba.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCM
import Definitions.hex_3a.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FirstChernHodgeTateFacts
import Definitions.hex_a1.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousPhz
import Definitions.hex_a1.hex_76.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_NonLagrangianCosetsBijection
import Definitions.hex_8a.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCA
import Definitions.hex_e8.hex_29.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_UnfoldingIntegral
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
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
set_option linter.style.haveILetI false

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_countable_ratV__f8dcc3c2dcf2 (L : LD d) : Countable L.ratV := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«countable_ratV'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_countable_ratV__f8dcc3c2dcf2
