-- Prove2me | Theorems.hex_9f.hex_dc.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_valS_empty_le
-- name    : Formalism.MainNotions.G.Joints.PlaneGramSpan.valS_empty_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:46:34.023108+00:00
-- url     : https://prove2.me/theorems/9fdcf58a-e55a-5a1a-bf9d-91e2e9e47e27
-- title:
--   Plane Gram Span: val S empty le
-- statement:
--   The Plane Gram Span construction uses the val S empty le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L327-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L327-L341

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.PlaneGramSpan.valS_empty_le {R : Type} [Field R] {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι)
    (F : MvPolynomial (ι × Fin n) R) (hF : F ≠ 0) (th : ℤ) (h : ((th : ℤ) : WithTop ℤ) ≤ valS LL (∅ : Set ι) F) :
    th ≤ 0 := by sorry
