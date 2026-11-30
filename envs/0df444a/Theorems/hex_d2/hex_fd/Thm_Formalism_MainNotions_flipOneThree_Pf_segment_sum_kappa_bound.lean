-- Prove2me | Theorems.hex_d2.hex_fd.Thm_Formalism_MainNotions_flipOneThree_Pf_segment_sum_kappa_bound
-- name    : Formalism.MainNotions.flipOneThree.Pf.segment_sum_kappa_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:06:22.916264+00:00
-- url     : https://prove2.me/theorems/d2fd0fff-d34c-5a03-9ab6-fdd44cf6aa18
-- title:
--   Pf: segment sum kappa bound
-- statement:
--   The Pf construction uses the segment sum kappa bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L179-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L179-L218

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.segment_sum_kappa_bound (D : Formalism.BasicNotions.D7) (K : Cst) (hK : K.Pos) (hA : K.admitted D) (X : Dat) (hF : MeanKappaNumericalFacts K X)
    (R : RS X.p X.n') (jj : Fin (numSeg X.TT)) (B : X.TT → ℕ) (hB : ∀ s, B s ∈ X.WbP K)
    (hc : 0 < (X.WaP K).card) :
    ∑ A ∈ Fintype.piFinset (fun _ : X.TT => X.WaP K),
        kapTI R.O K.C₀ K.CA K.CE1 K.CE2 K.Cm X.p X.n' X.m X.TT X.G' X.N₁ X.Y X.a X.b' X.c4 (ex A) (ex B) jj ≤
      ((X.WaP K).card : ℝ) ^ X.N * (K.CA * ((segS X.TT jj : ℝ) + 1) * X.N₁ / X.Y) := by sorry
