-- Prove2me | Theorems.hex_67.hex_46.Thm_DiscreteGroups_sglob_LConvGenM_rankOne_mul_self
-- name    : DiscreteGroups.sglob.LConvGenM.rankOne_mul_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:03:23.562504+00:00
-- url     : https://prove2.me/theorems/6746e63f-20d9-5d24-ace8-1cbfab43917d
-- title:
--   LConv Gen M: rank One mul self
-- statement:
--   The LConv Gen M construction uses the rank One mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RankOneTopLeftZero.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RankOneTopLeftZero.lean#L62-L68

import Definitions.hex_de.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_EntriesOfMemUnipRad
import Definitions.hex_2b.hex_93.Def_Development_DiscreteGroups_GlobalIrreducibility_RankOneTopLeftZero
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
variable (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j) (ξ : Fin n → k)

theorem DiscreteGroups.sglob.LConvGenM.rankOne_mul_self : R1 j hj hj1 ξ * R1 j hj hj1 ξ = (vrow j hj hj1 ξ (i0 j hj hj1)) • R1 j hj hj1 ξ := by sorry
