-- Prove2me | Theorems.hex_ac.hex_1f.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_colH_const
-- name    : Formalism.MainNotions.G.Joints.PlaneGramSpan.colH_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:42:26.00127+00:00
-- url     : https://prove2.me/theorems/ac1f75fe-2d03-5b93-b605-9c1451154ca0
-- title:
--   Plane Gram Span: col H const
-- statement:
--   The Plane Gram Span construction uses the col H const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L155-L160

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

theorem Formalism.MainNotions.G.Joints.PlaneGramSpan.colH_const {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) (hun : ∀ i : Fin N, ¬ IsUsed mu c i) :
    ∀ i : Fin (N + 1), colH (mu i) c = colH (mu 0) c := by sorry
