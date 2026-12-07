-- Prove2me | Theorems.hex_b9.hex_11.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_cw_realAd_smul__f4d781b6769b
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_cw_realAd_smul__f4d781b6769b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:33:31.202551+00:00
-- url     : https://prove2.me/theorems/b911784b-7794-58c1-85fd-cdd0f0fa0a0f
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP cw real Ad smul  f4d781b6769b: P2 M Positivity Theory Siegel Weil Formula KFP cw real Ad smul  f4d781b6769b
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP cw real Ad smul  f4d781b6769b construction uses the P2 M Positivity Theory Siegel Weil Formula KFP cw real Ad smul  f4d781b6769b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/GeoLine.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/GeoLine.lean#L25-L27

import Definitions.hex_68.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_GeoRot
import Definitions.hex_44.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_DZMulDZInv
import Definitions.hex_24.hex_08.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_GeoLine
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

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_cw_realAd_smul__f4d781b6769b (w : InfinitePlace F) {p q : Type} (r : ℝ) (X : Matrix p q (AE F E)) :
    d.cw w (realAd F r • X) = (r : ℂ) • d.cw w X := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«cw_realAd_smul'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_cw_realAd_smul__f4d781b6769b
