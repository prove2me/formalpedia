-- Prove2me | Theorems.hex_7b.hex_37.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_chainEmb_inj
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.chainEmb_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:13:06.690154+00:00
-- url     : https://prove2.me/theorems/7b379107-954e-5d3f-aeb4-aa8f879c3a67
-- title:
--   Symmetric Form Blocks: chain Emb inj
-- statement:
--   The Symmetric Form Blocks construction uses the chain Emb inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PlusAWICondition.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PlusAWICondition.lean#L45-L48

import Definitions.hex_7a.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiSmulRight
import Definitions.hex_e5.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
import Theorems.hex_bf.hex_61.Thm_Formalism_GM_FockB_chainEmb_inj
import Theorems.hex_e3.hex_9e.Thm_Formalism_InvariantFactorPaths_KP_LL_chainEmb_inj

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
open MvPolynomial Finset Formalism.GM.ProjS
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : Formalism.GM.M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.chainEmb_inj : Function.Injective (Formalism.GM.M.chainEmb N r G.T.t) := by sorry
