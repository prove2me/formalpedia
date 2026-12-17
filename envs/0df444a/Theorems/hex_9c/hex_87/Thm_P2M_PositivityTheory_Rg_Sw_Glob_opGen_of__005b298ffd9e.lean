-- Prove2me | Theorems.hex_9c.hex_87.Thm_P2M_PositivityTheory_Rg_Sw_Glob_opGen_of__005b298ffd9e
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_opGen_of__005b298ffd9e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:47:14.64939+00:00
-- url     : https://prove2.me/theorems/9c87600d-c705-5c9a-b0a1-380bf4c8164b
-- title:
--   P2 M Positivity Theory Rg Sw Glob op Gen of  005b298ffd9e: P2 M Positivity Theory Rg Sw Glob op Gen of  005b298ffd9e
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob op Gen of  005b298ffd9e construction uses the P2 M Positivity Theory Rg Sw Glob op Gen of  005b298ffd9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenOf.lean#L21-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenOf.lean#L21-L115

import Definitions.hex_b4.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenC
import Definitions.hex_8c.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob

theorem P2M_PositivityTheory_Rg_Sw_Glob_opGen_of__005b298ffd9e (hU : UnipTau) (hLv : LeviTau) (hW : WEx) (hS : SchOps) (hF : FTfact) : OpGen := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«opGen_of'» := P2M_PositivityTheory_Rg_Sw_Glob_opGen_of__005b298ffd9e
