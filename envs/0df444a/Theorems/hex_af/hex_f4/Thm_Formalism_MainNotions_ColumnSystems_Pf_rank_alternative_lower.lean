-- Prove2me | Theorems.hex_af.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_rank_alternative_lower
-- name    : Formalism.MainNotions.ColumnSystems.Pf.rank_alternative_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:15.024274+00:00
-- url     : https://prove2.me/theorems/aff4ad25-1eb0-5850-8609-11e00aac7cad
-- title:
--   Pf: rank alternative lower
-- statement:
--   The Pf construction uses the rank alternative lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L302-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L302-L374

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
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
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.rank_alternative_lower (h : Std C0 Cde CE1 CE2 1 X) {Ckap : ℝ} (hCk : 3 ≤ Ckap) {m : ℝ} (hm : 0 ≤ m)
    (R : Fin (numSeg X.TT) → ℝ) (hR0 : ∀ j, 0 ≤ R j) (dim : ℝ)
    (hdim : dim = ∏ s ∈ X.TT, (sd X.m (X.aT s) : ℝ) * (sd X.m (X.bT s) : ℝ))
    (hseg : ∀ j, (⌈m⌉₊ : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * X.N1 * X.La C0 / X.k →
      lowFac C0 CE1 CE2 X j ⌈m⌉₊ *
        ((symDim (X.m + 1) ((X.seg C0 CE1 CE2 j).A0 X.p) *
          (∏ i, sd X.m (X.bT (segPos X.TT j i)) * sd X.m (X.aT (segPos X.TT j i))) *
          sd X.m (X.bT (segNext X.TT j)) : ℕ) : ℝ) ≤ R j) :
    (1 - kappaMarginBound Ckap X.N X.k X.Q m X.N1 X.b' X.Y (X.E0 C0 CE1 CE2) X.a (X.La C0)) * dim ≤
      gaussianNumber (X.p ^ X.n') (X.m + 1) * ∏ j, R j := by sorry
