-- Prove2me | Theorems.hex_99.hex_0b.Thm_PositivityTheory_SiegelWeilFormula_KFP_hg_sch
-- name    : PositivityTheory.SiegelWeilFormula.KFP.hg_sch
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:21:31.573801+00:00
-- url     : https://prove2.me/theorems/990b54b4-fc85-5c9f-8800-3ef849f741a0
-- title:
--   KFP: hg sch
-- statement:
--   The KFP construction uses the hg sch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/MemFockOf.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealAdelicFockSpace/MemFockOf.lean#L17-L19

import Definitions.hex_3f.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_JnArcFin
import Definitions.hex_af.hex_4c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_HgSch
import Definitions.hex_17.hex_08.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WeilRepresentationGenerators_FockOf
import Definitions.hex_da.hex_96.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_MemFockOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b8.hex_38.Thm_PositivityTheory_SiegelWeilFormula_KFP_OswGen_hg_sch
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

theorem PositivityTheory.SiegelWeilFormula.KFP.hg_sch (R : RD d) {νf : Measure (Yf d)} (hνf : νf.IsAddHaarMeasure) {f : Mx F E d.m d.n → ℂ} (hf : f ∈ d.schM)
    {g : Yf d → ℂ} (hg' : g ∈ SB (Yf d)) : ∃ h : 𝓢(Vw d, ℂ), ⇑h = hg R νf f g := by sorry
