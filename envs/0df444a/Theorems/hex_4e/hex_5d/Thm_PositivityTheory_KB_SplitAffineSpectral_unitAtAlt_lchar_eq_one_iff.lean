-- Prove2me | Theorems.hex_4e.hex_5d.Thm_PositivityTheory_KB_SplitAffineSpectral_unitAtAlt_lchar_eq_one_iff
-- name    : PositivityTheory.KB.SplitAffineSpectral.unitAtAlt.lchar_eq_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:00:00.560728+00:00
-- url     : https://prove2.me/theorems/4e5d33d3-b64d-5786-9930-d83f20b5b73b
-- title:
--   unit At Alt: lchar eq one iff
-- statement:
--   The unit At Alt construction uses the lchar eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/LcharKerNotFiniteIndex.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/LcharKerNotFiniteIndex.lean#L25-L41

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_6e.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_LcharKerNotFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.unitAtAlt
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.SplitAffineSpectral.unitAtAlt.lchar_eq_one_iff (a : InfinitePlace L → ℕ) (v : (𝓞 L)ˣ) :
    lchar a v = 1 ↔ ∏ w, (w (algebraMap (𝓞 L) L (v : 𝓞 L))) ^ a w = 1 := by sorry
