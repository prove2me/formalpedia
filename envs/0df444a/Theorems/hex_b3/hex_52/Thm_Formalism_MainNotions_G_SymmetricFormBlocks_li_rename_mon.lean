-- Prove2me | Theorems.hex_b3.hex_52.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_li_rename_mon
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.li_rename_mon
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T09:55:30.232087+00:00
-- url     : https://prove2.me/theorems/b352207b-d1ea-4814-9734-0e09247f1c89
-- title:
--   Symmetric Form Blocks: li rename mon
-- statement:
--   The Symmetric Form Blocks construction uses the li rename mon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LiRenameMon.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LiRenameMon.lean#L39-L53

import Definitions.hex_94.hex_a8.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_SSDirect
import Definitions.hex_80.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LiRenameMon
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
open MvPolynomial Finset Formalism.GM.M.SSD
variable {σ τ K : Type} [Field K] [DecidableEq σ] (e : τ → σ) (he : Function.Injective e)
include he

theorem Formalism.MainNotions.G.SymmetricFormBlocks.li_rename_mon (M : Finset (σ →₀ ℕ)) (hM : ∀ β ∈ M, ∀ x, β (e x) = 0) {ι : Type} (b : ι → MvPolynomial τ K)
    (hb : LinearIndependent K b) :
    LinearIndependent K (fun q : (Σ _ : M, ι) => rename e (b q.2) * monomial ((q.1 : σ →₀ ℕ)) 1) := by sorry
