-- Prove2me | Theorems.hex_ad.hex_15.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_inclR_smul__6d6df5531100
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_inclR_smul__6d6df5531100
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:45:27.551483+00:00
-- url     : https://prove2.me/theorems/ad15659c-5c73-59c7-b280-7e10a88e888d
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 Meas incl R smul  6d6df5531100: P2 M Positivity Theory Siegel Weil Formula Act C5 Meas incl R smul  6d6df5531100
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 Meas incl R smul  6d6df5531100 construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 Meas incl R smul  6d6df5531100 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/InclRSmul.lean#L212-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/InclRSmul.lean#L212-L215

import Definitions.hex_ee.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_LinearFormAdelic
import Definitions.hex_38.hex_66.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PhzEqFlat
import Definitions.hex_5e.hex_73.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousNilpotentFramePart
import Definitions.hex_4f.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_RatVecCountable
import Definitions.hex_35.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_InclRSmul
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
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.Meas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_inclR_smul__6d6df5531100 (f : F) (e : E) :
    inclR (F := F) (AF F) (f • e) = algebraMap F (AF F) f • inclR (F := F) (AF F) e := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«Meas».«inclR_smul'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_inclR_smul__6d6df5531100
