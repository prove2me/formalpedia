-- Prove2me | Theorems.hex_bb.hex_45.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_pderiv_chain_mono
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.pderiv_chain_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:13:08.299664+00:00
-- url     : https://prove2.me/theorems/bb4539c4-83c4-5f59-9870-c5ca8bc9d4ca
-- title:
--   Symmetric Form Blocks: pderiv chain mono
-- statement:
--   The Symmetric Form Blocks construction uses the pderiv chain mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PlusAWICondition.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PlusAWICondition.lean#L25-L35

import Definitions.hex_7a.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiSmulRight
import Definitions.hex_e5.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.pderiv_chain_mono (n : ℕ) (m : Formalism.GM.M.BVar N r G.T.t →₀ ℕ) (hm : m ∈ xiMons (r := r) G n)
    (a : Fin N) (c : Fin r) : pderiv (Sum.inl (Fin.castSucc a, c)) (monomial m (1 : ℚ_[p])) = 0 := by sorry
