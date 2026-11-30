-- Prove2me | Theorems.hex_50.hex_f5.Thm_DiscreteGroups_sglob_LConvGenF_ball_mono
-- name    : DiscreteGroups.sglob.LConvGenF.ball_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:26:31.724048+00:00
-- url     : https://prove2.me/theorems/50f5101a-e1a1-5344-89f4-aa720a61e494
-- title:
--   LConv Gen F: ball mono
-- statement:
--   The LConv Gen F construction uses the ball mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MulMemBall.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MulMemBall.lean#L33-L34

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_6e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WhittakerFunctionalTorusValuationBound
import Definitions.hex_f8.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_MulMemBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.SplitWeil ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem DiscreteGroups.sglob.LConvGenF.ball_mono {s t : kˣ} (h : valuation k (s : k) ≤ valuation k (t : k)) {a : k} (ha : a ∈ ball s) :
    a ∈ ball t := by sorry
