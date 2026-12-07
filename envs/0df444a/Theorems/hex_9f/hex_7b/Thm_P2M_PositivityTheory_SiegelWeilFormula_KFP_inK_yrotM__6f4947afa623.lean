-- Prove2me | Theorems.hex_9f.hex_7b.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_inK_yrotM__6f4947afa623
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_inK_yrotM__6f4947afa623
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:22:10.045942+00:00
-- url     : https://prove2.me/theorems/9f7be071-ef5c-54eb-9cb5-13eeee293eaa
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP in K yrot M  6f4947afa623: P2 M Positivity Theory Siegel Weil Formula KFP in K yrot M  6f4947afa623
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP in K yrot M  6f4947afa623 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP in K yrot M  6f4947afa623 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/RotVac.lean#L53-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/RotVac.lean#L53-L71

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_56.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LocAddOf
import Definitions.hex_83.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_LiftExOf
import Definitions.hex_35.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ProdGenMem
import Definitions.hex_61.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_RotVac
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
open Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_inK_yrotM__6f4947afa623 (n : ℕ) (s : ℤˣ) (t : ℝ) : InK (yrotM n s t) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«inK_yrotM'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_inK_yrotM__6f4947afa623
