-- Prove2me | Theorems.hex_d2.hex_e5.Thm_P2M_PositivityTheory_Rg_Sw_Glob_OG_compAt_one__60fbd97c225f
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_OG_compAt_one__60fbd97c225f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:55:09.651414+00:00
-- url     : https://prove2.me/theorems/d2e5b948-f0ac-5b86-9992-0595966ca309
-- title:
--   P2 M Positivity Theory Rg Sw Glob OG comp At one  60fbd97c225f: P2 M Positivity Theory Rg Sw Glob OG comp At one  60fbd97c225f
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob OG comp At one  60fbd97c225f construction uses the P2 M Positivity Theory Rg Sw Glob OG comp At one  60fbd97c225f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenC.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenC.lean#L21-L24

import Definitions.hex_a3.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenB
import Definitions.hex_b4.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenC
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.OG
variable {D : D7}

theorem P2M_PositivityTheory_Rg_Sw_Glob_OG_compAt_one__60fbd97c225f (θ : InfFam D) (τ : D.what₂.Tau) {n : ℕ} : compAt θ τ (1 : Mx D n n) = 1 := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«OG».«compAt_one'» := P2M_PositivityTheory_Rg_Sw_Glob_OG_compAt_one__60fbd97c225f
