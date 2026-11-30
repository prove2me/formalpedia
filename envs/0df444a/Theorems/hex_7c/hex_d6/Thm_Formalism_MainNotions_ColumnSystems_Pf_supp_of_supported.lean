-- Prove2me | Theorems.hex_7c.hex_d6.Thm_Formalism_MainNotions_ColumnSystems_Pf_supp_of_supported
-- name    : Formalism.MainNotions.ColumnSystems.Pf.supp_of_supported
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:31.058481+00:00
-- url     : https://prove2.me/theorems/7cd6d295-a1ea-5ade-b90d-6cb64c12c778
-- title:
--   Pf: supp of supported
-- statement:
--   The Pf construction uses the supp of supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L36-L40

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] {σ : Type}

theorem Formalism.MainNotions.ColumnSystems.Pf.supp_of_supported {A : Set σ} {F : MvPolynomial σ K} (hF : F ∈ supported K A) {a : σ →₀ ℕ}
    (ha : a ∈ F.support) : (a.support : Set σ) ⊆ A := by sorry
