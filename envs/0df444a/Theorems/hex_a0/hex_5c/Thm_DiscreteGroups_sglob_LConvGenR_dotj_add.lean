-- Prove2me | Theorems.hex_a0.hex_5c.Thm_DiscreteGroups_sglob_LConvGenR_dotj_add
-- name    : DiscreteGroups.sglob.LConvGenR.dotj_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:30.63588+00:00
-- url     : https://prove2.me/theorems/a05c5874-0bee-52a4-948f-e97274de1747
-- title:
--   LConv Gen R: dotj add
-- statement:
--   The LConv Gen R construction uses the dotj add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DotjUpdate.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DotjUpdate.lean#L20-L23

import Definitions.hex_bb.hex_f9.Def_Development_DiscreteGroups_GlobalIrreducibility_NeTopOfConj
import Definitions.hex_aa.hex_8f.Def_Development_DiscreteGroups_GlobalIrreducibility_DotjUpdate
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix DiscreteGroups.sglob.LConvGenM DiscreteGroups.sglob.LConvGenF
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenR
variable {k : Type} [Field k] {n : ℕ}

theorem DiscreteGroups.sglob.LConvGenR.dotj_add (j : ℕ) (ξ c d : Fin n → k) : dotj j ξ (c + d) = dotj j ξ c + dotj j ξ d := by sorry
