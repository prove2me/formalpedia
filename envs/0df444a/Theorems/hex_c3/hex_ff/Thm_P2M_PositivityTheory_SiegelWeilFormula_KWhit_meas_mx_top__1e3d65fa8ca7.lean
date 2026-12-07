-- Prove2me | Theorems.hex_c3.hex_ff.Thm_P2M_PositivityTheory_SiegelWeilFormula_KWhit_meas_mx_top__1e3d65fa8ca7
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KWhit_meas_mx_top__1e3d65fa8ca7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:37:57.424522+00:00
-- url     : https://prove2.me/theorems/c3ff895c-c487-56c3-975f-4dbb40973eb0
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KWhit meas mx top  1e3d65fa8ca7: P2 M Positivity Theory Siegel Weil Formula KWhit meas mx top  1e3d65fa8ca7
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KWhit meas mx top  1e3d65fa8ca7 construction uses the P2 M Positivity Theory Siegel Weil Formula KWhit meas mx top  1e3d65fa8ca7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/MeasTop.lean#L47-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/MeasTop.lean#L47-L73

import Definitions.hex_92.hex_94.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_IsPureTIff
import Definitions.hex_06.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_MeasProps
import Definitions.hex_36.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_TupSplit
import Definitions.hex_0d.hex_15.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_MeasTop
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
open scoped TensorProduct NNReal Matrix
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KWhit_meas_mx_top__1e3d65fa8ca7 (d : SD σ) : IsTopologicalAddGroup (Mx F E d.m d.n) ∧ LocallyCompactSpace (Mx F E d.m d.n) ∧
    SecondCountableTopology (Mx F E d.m d.n) ∧ BorelSpace (Mx F E d.m d.n) ∧ Countable d.ratM := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KWhit».«meas_mx_top'» := P2M_PositivityTheory_SiegelWeilFormula_KWhit_meas_mx_top__1e3d65fa8ca7
