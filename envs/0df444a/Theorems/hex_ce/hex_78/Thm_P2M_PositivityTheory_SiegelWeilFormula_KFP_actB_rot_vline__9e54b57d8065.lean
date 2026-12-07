-- Prove2me | Theorems.hex_ce.hex_78.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_actB_rot_vline__9e54b57d8065
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_actB_rot_vline__9e54b57d8065
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:33:21.060433+00:00
-- url     : https://prove2.me/theorems/ce785557-480d-55bc-a2a2-6105314a21b9
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP act B rot vline  9e54b57d8065: P2 M Positivity Theory Siegel Weil Formula KFP act B rot vline  9e54b57d8065
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP act B rot vline  9e54b57d8065 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP act B rot vline  9e54b57d8065 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/GeoLine.lean#L51-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/GeoLine.lean#L51-L70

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

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_actB_rot_vline__9e54b57d8065 (R : RD d) (t : ℝ) {W : Mx F E d.m d.n} (hW : finOne F • W = 0) (z : ℂ) :
    actB (cA σ) (rot R t) (vline R W z) = vline R W (Complex.exp (-(t * Complex.I)) * z) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«actB_rot_vline'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_actB_rot_vline__9e54b57d8065
