-- Prove2me | Theorems.hex_5d.hex_bb.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_li_K
-- name    : Formalism.MainNotions.G.Joints.PlaneGramSpan.li_K
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:42:26.797179+00:00
-- url     : https://prove2.me/theorems/5dbb2668-d154-5e30-8ba4-b332761ab662
-- title:
--   Plane Gram Span: li K
-- statement:
--   The Plane Gram Span construction uses the li K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L409-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L409-L421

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.Joints.PlaneGramSpan.li_K (h3a : Formalism.MainNotions.PlaneGramData.PathColumnBasisAtRing O) (N r : ℕ) [NeZero r] (LL : Letters (Fin N)) (d : Fin N → ℕ) :
    LinearIndependent (KK O) (fun x : Idx N r LL d => Psi (KK O) x.1.1.mu x.1.2) := by sorry
