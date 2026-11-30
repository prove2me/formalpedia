-- Prove2me | Theorems.hex_d9.hex_16.Thm_PositivityTheory_Rg_Sw_Glob_locIwasawa
-- name    : PositivityTheory.Rg.Sw.Glob.locIwasawa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:18:07.50313+00:00
-- url     : https://prove2.me/theorems/d9160936-533e-57e3-9d13-74d5a677dfc1
-- title:
--   Glob: loc Iwasawa
-- statement:
--   The Glob construction uses the loc Iwasawa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SplitB.lean#L152-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SplitB.lean#L152-L201

import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_c8.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SplitB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.locIwasawa (y : GR n) : ∃ q k₀ : GR n, y = q * k₀ ∧ (mR q).toBlocks₂₁ = 0 ∧ InK (mR k₀) ∧
    hLoc y = ‖(mR q).toBlocks₁₁.det‖ ^ 2 := by sorry
