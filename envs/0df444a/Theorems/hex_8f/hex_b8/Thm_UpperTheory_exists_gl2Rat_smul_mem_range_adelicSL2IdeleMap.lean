-- Prove2me | Theorems.hex_8f.hex_b8.Thm_UpperTheory_exists_gl2Rat_smul_mem_range_adelicSL2IdeleMap
-- name    : UpperTheory.exists_gl2Rat_smul_mem_range_adelicSL2IdeleMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:07:34.66975+00:00
-- url     : https://prove2.me/theorems/8fb80a5f-b14e-52c1-8a22-4b9e5932b4a8
-- title:
--   Upper Theory: exists gl2 Rat smul mem range adelic SL2 Idele Map
-- statement:
--   The Upper Theory construction uses the exists gl2 Rat smul mem range adelic SL2 Idele Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicSL2/ExistsGl2RatSmulMemRangeAdelicSL2IdeleMap.lean#L36-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicSL2/ExistsGl2RatSmulMemRangeAdelicSL2IdeleMap.lean#L36-L62

import Definitions.hex_5b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_MeasurableSetUS
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_bd.hex_37.Def_Development_AutomorphicArithmetic_AdelicSL2_ExistsGl2RatSmulMemRangeAdelicSL2IdeleMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.Fb
open scoped Classical ENNReal NNReal

theorem UpperTheory.exists_gl2Rat_smul_mem_range_adelicSL2IdeleMap :
    ∀ x : GG, ∃ γ : Ga, γ • x ∈ Set.range pm := by sorry
