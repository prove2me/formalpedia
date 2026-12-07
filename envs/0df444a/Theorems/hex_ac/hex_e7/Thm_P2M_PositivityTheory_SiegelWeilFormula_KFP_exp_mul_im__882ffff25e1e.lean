-- Prove2me | Theorems.hex_ac.hex_e7.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_exp_mul_im__882ffff25e1e
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_exp_mul_im__882ffff25e1e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:36:30.101513+00:00
-- url     : https://prove2.me/theorems/ace71d35-705c-55dd-a44e-5b2c519974b3
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP exp mul im  882ffff25e1e: P2 M Positivity Theory Siegel Weil Formula KFP exp mul im  882ffff25e1e
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP exp mul im  882ffff25e1e construction uses the P2 M Positivity Theory Siegel Weil Formula KFP exp mul im  882ffff25e1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/GeoLine.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/GeoLine.lean#L37-L43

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

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_exp_mul_im__882ffff25e1e (t : ℝ) (z : ℂ) :
    (Complex.exp (-(t * Complex.I)) * z).im = z.im * Real.cos t - z.re * Real.sin t := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«exp_mul_im'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_exp_mul_im__882ffff25e1e
