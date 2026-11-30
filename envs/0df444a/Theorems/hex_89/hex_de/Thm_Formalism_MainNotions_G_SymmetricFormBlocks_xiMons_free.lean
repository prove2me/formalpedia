-- Prove2me | Theorems.hex_89.hex_de.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_xiMons_free
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.xiMons_free
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:03:37.446957+00:00
-- url     : https://prove2.me/theorems/89de2ed9-8803-58c0-beb9-6ba2ba4eedff
-- title:
--   Symmetric Form Blocks: xi Mons free
-- statement:
--   The Symmetric Form Blocks construction uses the xi Mons free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LvlDimCondition.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LvlDimCondition.lean#L43-L49

import Definitions.hex_b0.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimGen
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
import Definitions.hex_c5.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimCondition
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
open MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.xiMons_free (n : ℕ) : ∀ β ∈ xiMons (r := r) G n, ∀ x, β (Formalism.GM.M.chainEmb N r G.T.t x) = 0 := by sorry
