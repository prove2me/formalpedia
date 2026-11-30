-- Prove2me | Theorems.hex_4e.hex_e2.Thm_PositivityTheory_Rg_Sw_Glob_hLoc_mul
-- name    : PositivityTheory.Rg.Sw.Glob.hLoc_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:18:05.54992+00:00
-- url     : https://prove2.me/theorems/4ee26f25-e733-5add-8e33-a49cdb3407b4
-- title:
--   Glob: h Loc mul
-- statement:
--   The Glob construction uses the h Loc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SplitB.lean#L75-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SplitB.lean#L75-L105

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

theorem PositivityTheory.Rg.Sw.Glob.hLoc_mul (q k₀ : GR n) (hq : (mR q).toBlocks₂₁ = 0) (hk : InK (mR k₀)) :
    hLoc (q * k₀) = ‖(mR q).toBlocks₁₁.det‖ ^ 2 := by sorry
