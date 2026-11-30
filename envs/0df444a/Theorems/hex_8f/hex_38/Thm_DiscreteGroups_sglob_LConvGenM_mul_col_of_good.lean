-- Prove2me | Theorems.hex_8f.hex_38.Thm_DiscreteGroups_sglob_LConvGenM_mul_col_of_good
-- name    : DiscreteGroups.sglob.LConvGenM.mul_col_of_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:27:41.372205+00:00
-- url     : https://prove2.me/theorems/8f384124-a501-516c-8ab3-0f5be6d2f91e
-- title:
--   LConv Gen M: mul col of good
-- statement:
--   The LConv Gen M construction uses the mul col of good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MulRowOfGood.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MulRowOfGood.lean#L27-L32

import Definitions.hex_a9.hex_c0.Def_Development_DiscreteGroups_GlobalIrreducibility_ColUSingleOfGe
import Definitions.hex_c3.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_MulRowOfGood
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

theorem DiscreteGroups.sglob.LConvGenM.mul_col_of_good {j : ℕ} {Y : Matrix (Fin n) (Fin n) k} (hY : Good j Y) (M : Matrix (Fin n) (Fin n) k)
    {i l : Fin n} (hl : j + 1 ≤ l.val) : (M * Y) i l = M i l := by sorry
