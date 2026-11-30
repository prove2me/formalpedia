-- Prove2me | Theorems.hex_60.hex_0c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_clSum_levels
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.clSum_levels
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:00:14.459961+00:00
-- url     : https://prove2.me/theorems/600ce742-2611-573c-b413-084453ef884d
-- title:
--   Symmetric Form Blocks: cl Sum levels
-- statement:
--   The Symmetric Form Blocks construction uses the cl Sum levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SegmentWeightedCountingBoundOfAllRemainingBounds.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SegmentWeightedCountingBoundOfAllRemainingBounds.lean#L31-L38

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_76.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_Imports
import Definitions.hex_57.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SegmentWeightedCountingBoundOfAllRemainingBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.clSum_levels (dl : DCl X) (aTop : Fin X.s → ℕ) (f : SegBlock X.s X.r → Lv C0 CE1 CE2 X → ℕ) :
    ((clSum C0 CE1 CE2 X (fun b => ∑ x ∈ lv C0 CE1 CE2 X aTop b, f b x) aTop dl : ℕ) : ℝ) =
      ∑ z ∈ idx C0 CE1 CE2 X dl aTop, (f z.1 z.2 : ℝ) := by sorry
