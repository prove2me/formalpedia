-- Prove2me | Theorems.hex_bc.hex_57.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_inclR_eq__7cc758475519
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_inclR_eq__7cc758475519
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:16:35.609958+00:00
-- url     : https://prove2.me/theorems/bc5745cf-f5b0-5d48-a646-555b2aa8af58
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 Meas incl R eq  7cc758475519: P2 M Positivity Theory Siegel Weil Formula Act C5 Meas incl R eq  7cc758475519
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 Meas incl R eq  7cc758475519 construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 Meas incl R eq  7cc758475519 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/LinearFormAdelic.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/LinearFormAdelic.lean#L19-L19

import Definitions.hex_db.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_BMat
import Definitions.hex_ee.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_LinearFormAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.Meas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_inclR_eq__7cc758475519 (x : E) : inclR (F := F) (AF F) x = (1 : AF F) ⊗ₜ[F] x := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«Meas».«inclR_eq'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_inclR_eq__7cc758475519
