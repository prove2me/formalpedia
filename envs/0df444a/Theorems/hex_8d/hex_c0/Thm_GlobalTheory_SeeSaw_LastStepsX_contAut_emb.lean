-- Prove2me | Theorems.hex_8d.hex_c0.Thm_GlobalTheory_SeeSaw_LastStepsX_contAut_emb
-- name    : GlobalTheory.SeeSaw.LastStepsX.contAut_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:16:02.083999+00:00
-- url     : https://prove2.me/theorems/8dc0ff7a-47b1-55f7-ac2b-36bf0abfcc9c
-- title:
--   Last Steps X: cont Aut emb
-- statement:
--   The Last Steps X construction uses the cont Aut emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsTransportLinearRelations.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsTransportLinearRelations.lean#L51-L56

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLinearRelationDensityOfUnfoldingStepsStatement
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientPara
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HandBFSmul
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_8e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsTransportLinearRelations
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LastStepsX
variable {D : D7}

theorem GlobalTheory.SeeSaw.LastStepsX.contAut_emb {S A B : HSp D} (o : OrthDec S A B) {f : GA D S → ℂ} (hf : IsContAut S f) :
    Continuous (fun h : GA D A => f (o.emb (h, 1))) ∧ ∀ γ ∈ GQ A, ∀ g, f (o.emb (γ * g, 1)) = f (o.emb (g, 1)) := by sorry
