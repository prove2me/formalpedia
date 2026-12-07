-- Prove2me | Theorems.hex_9c.hex_23.Thm_PositivityTheory_SiegelWeilFormula_TW_UpToPf_w_cols
-- name    : PositivityTheory.SiegelWeilFormula.TW.UpToPf.w_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:08:07.022938+00:00
-- url     : https://prove2.me/theorems/9c23907b-f4ba-5135-9ff8-7e8d552deae1
-- title:
--   Up To Pf: w cols
-- statement:
--   The Up To Pf construction uses the w cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalWeilElements/TtSmul.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalWeilElements/TtSmul.lean#L16-L34

import Definitions.hex_4e.hex_78.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeylTheta_TWeylOf
import Definitions.hex_34.hex_4e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DarbouxCharts_DarbouxAnti
import Definitions.hex_c4.hex_91.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalWeilElements_TtSmul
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TW PositivityTheory.SiegelWeilFormula.TW.UpToPf
open PositivityTheory.SiegelWeilFormula.Tpar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.TW.UpToPf.w_cols (d : SD σ) {ε : ℤˣ} {w : d.G} (hw : d.IsW ε w) :
    mat2 w * incM F d.b.1.toCols₂ = incM F d.b.1.toCols₁ ∧
    mat2 w⁻¹ * incM F d.b.1.toCols₂ = ((ε : ℤ) : AE F E) • incM F d.b.1.toCols₁ := by sorry
