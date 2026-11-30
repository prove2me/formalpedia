-- Prove2me | Theorems.hex_97.hex_e0.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_le_expM
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.le_expM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:47:27.107908+00:00
-- url     : https://prove2.me/theorems/97e0a01b-81a6-5dc7-ae55-9f9d7b327841
-- title:
--   Symmetric Form Blocks: le exp M
-- statement:
--   The Symmetric Form Blocks construction uses the le exp M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BlockValuationZpOfLatticeInclusion.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BlockValuationZpOfLatticeInclusion.lean#L13-L15

import Definitions.hex_e3.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegFactNeZero
import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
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
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.le_expM (l : (Fin G.T.t → ℕ) × ℕ) (hl : l ∈ levels G) :
    padicValNat p (lvC (r := r) G l.1 l.2 * degFact G l.1 l.2) ≤ expM p (r := r) G := by sorry
