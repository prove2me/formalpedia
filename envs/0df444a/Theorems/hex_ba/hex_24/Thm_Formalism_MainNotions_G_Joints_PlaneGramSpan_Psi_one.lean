-- Prove2me | Theorems.hex_ba.hex_24.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_Psi_one
-- name    : Formalism.MainNotions.G.Joints.PlaneGramSpan.Psi_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:42:31.333167+00:00
-- url     : https://prove2.me/theorems/ba2443cd-44e8-5c84-8762-83eea790d441
-- title:
--   Plane Gram Span: Psi one
-- statement:
--   The Plane Gram Span construction uses the Psi one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L145-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L145-L153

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

theorem Formalism.MainNotions.G.Joints.PlaneGramSpan.Psi_one (R : Type*) [CommRing R] {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (c0 : ℤ)
    (hc0 : c0 ∈ colRange mu) (hun : ∀ c, c ≠ c0 → ∀ i : Fin N, ¬ IsUsed mu c i) (I : ℤ → Finset (Fin n))
    (hI : ∀ c, c ≠ c0 → I c = ∅) : Psi R mu I = Kcol R mu c0 N (I c0) := by sorry
