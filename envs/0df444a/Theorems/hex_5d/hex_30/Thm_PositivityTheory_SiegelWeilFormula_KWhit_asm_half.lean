-- Prove2me | Theorems.hex_5d.hex_30.Thm_PositivityTheory_SiegelWeilFormula_KWhit_asm_half
-- name    : PositivityTheory.SiegelWeilFormula.KWhit.asm_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T22:58:21.543697+00:00
-- url     : https://prove2.me/theorems/5d30083b-f15c-5aa6-80db-02927170c61e
-- title:
--   KWhit: asm half
-- statement:
--   The KWhit construction uses the asm half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/DictAsm.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/DictAsm.lean#L24-L27

import Definitions.hex_1e.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_WhitAtCOneIff
import Definitions.hex_55.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_GramZeroLeft
import Definitions.hex_78.hex_6e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_SectionLinearFinsetSum
import Definitions.hex_dc.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_DictAsm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
set_option linter.unusedSectionVars false

theorem PositivityTheory.SiegelWeilFormula.KWhit.asm_half : ⅟(2 : AF F) = algebraMap F (AF F) (1 / 2) := by sorry
