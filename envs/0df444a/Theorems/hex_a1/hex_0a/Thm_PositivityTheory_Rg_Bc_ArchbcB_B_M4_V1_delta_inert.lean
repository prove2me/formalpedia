-- Prove2me | Theorems.hex_a1.hex_0a.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_V1_delta_inert
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.delta_inert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:47:28.125316+00:00
-- url     : https://prove2.me/theorems/a10adabd-3969-5849-af33-c3c9dadb2d79
-- title:
--   V1: delta inert
-- statement:
--   The V1 construction uses the delta inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/InertDeltaFirstCaseEqPower.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/InertDeltaFirstCaseEqPower.lean#L104-L109

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_84.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_InertDeltaFirstCaseEqPower
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
open PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [IsCMField E]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.delta_inert (w : Pl E) (hw : ¬ IsSplitAt w) (μ : (w.adicCompletion E)ˣ →* ℂˣ)
    (Q₁ Q₂ : (w.adicCompletion E)[X]) :
    delta w μ Q₁ Q₂ = (-qh w) ^ (-ordL (resultant Q₁ Q₂)) := by sorry
