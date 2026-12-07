-- Prove2me | Theorems.hex_7d.hex_2c.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_exp_mul_re__300c2c3d1839
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_exp_mul_re__300c2c3d1839
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:36:30.236661+00:00
-- url     : https://prove2.me/theorems/7d2c91f8-e402-5283-b23f-1701f7bd5eb6
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP exp mul re  300c2c3d1839: P2 M Positivity Theory Siegel Weil Formula KFP exp mul re  300c2c3d1839
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP exp mul re  300c2c3d1839 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP exp mul re  300c2c3d1839 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/GeoLine.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/GeoLine.lean#L29-L35

import Definitions.hex_68.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_GeoRot
import Definitions.hex_44.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_DZMulDZInv
import Definitions.hex_24.hex_08.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_GeoLine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_exp_mul_re__300c2c3d1839 (t : ℝ) (z : ℂ) :
    (Complex.exp (-(t * Complex.I)) * z).re = z.re * Real.cos t + z.im * Real.sin t := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«exp_mul_re'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_exp_mul_re__300c2c3d1839
