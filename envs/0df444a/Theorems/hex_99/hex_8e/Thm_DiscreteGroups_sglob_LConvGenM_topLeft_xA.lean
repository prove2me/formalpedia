-- Prove2me | Theorems.hex_99.hex_8e.Thm_DiscreteGroups_sglob_LConvGenM_topLeft_xA
-- name    : DiscreteGroups.sglob.LConvGenM.topLeft_xA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:45.525135+00:00
-- url     : https://prove2.me/theorems/998e0108-1a17-5caa-8e96-2bce9096bbaa
-- title:
--   LConv Gen M: top Left x A
-- statement:
--   The LConv Gen M construction uses the top Left x A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/TopLeftXAInv.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/TopLeftXAInv.lean#L33-L36

import Definitions.hex_2b.hex_93.Def_Development_DiscreteGroups_GlobalIrreducibility_RankOneTopLeftZero
import Definitions.hex_9f.hex_87.Def_Development_DiscreteGroups_GlobalIrreducibility_TopLeftXAInv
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
variable (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j) (ξ : Fin n → k) (hξ : ξ (i0 j hj hj1) ≠ 0)
include hξ

theorem DiscreteGroups.sglob.LConvGenM.topLeft_xA : TopLeft j ((xA j hj hj1 ξ hξ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by sorry
