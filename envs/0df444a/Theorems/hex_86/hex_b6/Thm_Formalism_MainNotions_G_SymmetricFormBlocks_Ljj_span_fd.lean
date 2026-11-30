-- Prove2me | Theorems.hex_86.hex_b6.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_Ljj_span_fd
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.Ljj_span_fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:19:54.156208+00:00
-- url     : https://prove2.me/theorems/86b6c758-b5df-4d66-b897-394f5682eec4
-- title:
--   Symmetric Form Blocks: Ljj span fd
-- statement:
--   The Symmetric Form Blocks construction uses the Ljj span fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinrankLjjSpan.lean#L15-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinrankLjjSpan.lean#L15-L55

import Definitions.hex_f5.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemLevelsIff
import Definitions.hex_80.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestRankLProved
import Definitions.hex_6b.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PadicIntegersEmbeddingMapPrime
import Definitions.hex_06.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankLjjSpan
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
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
variable {p : ℕ} [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.Ljj_span_fd (j : Fin G.T.t → ℕ) (jp : ℕ) :
    FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Ljj p (r := r) G j jp : Set (MvPolynomial (Formalism.GM.M.BVar N r G.T.t) ℚ_[p]))) := by sorry
