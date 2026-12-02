-- Prove2me | Theorems.hex_ae.hex_7d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_commute_E_pderiv
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.commute_E_pderiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:19:18.466103+00:00
-- url     : https://prove2.me/theorems/ae7dcb79-b108-5ac8-9eb3-576a56365f6e
-- title:
--   Symmetric Form Blocks: commute E pderiv
-- statement:
--   The Symmetric Form Blocks construction uses the commute E pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CommuteEPderiv.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CommuteEPderiv.lean#L26-L30

import Definitions.hex_31.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBSelfAdj
import Definitions.hex_62.hex_ff.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_PhiInt
import Definitions.hex_e3.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommuteEPderiv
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
variable {p : ℕ} [Fact p.Prime] {σ : Type} {r : ℕ}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.commute_E_pderiv (w e : Fin r → σ) (v : σ) (hw : ∀ c, w c ≠ v) (he : ∀ c, e c ≠ v) :
    Commute (Formalism.GM.tieE (k := ℚ_[p]) w e) (pderiv v : Derivation ℚ_[p] (MvPolynomial σ ℚ_[p]) (MvPolynomial σ ℚ_[p])).toLinearMap := by sorry
