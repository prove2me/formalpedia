-- Prove2me | Theorems.hex_65.hex_b3.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_col_est
-- name    : Formalism.MainNotions.G.Joints.PlaneGramSpan.col_est
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:42:26.810685+00:00
-- url     : https://prove2.me/theorems/65b38537-4d2e-59e1-94bf-e74c2ed4678a
-- title:
--   Plane Gram Span: col est
-- statement:
--   The Plane Gram Span construction uses the col est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L171-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrSpanG.lean#L171-L256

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

theorem Formalism.MainNotions.G.Joints.PlaneGramSpan.col_est (h3b : Formalism.MainNotions.PlaneGramData.PathSpanAtRing O) {N r : ℕ} [NeZero r] {LL : Letters (Fin N)} {d : Fin N → ℕ}
    (P : PPath r N LL d) (c : ℤ) (J : Finset (Fin r))
    (hJ : J.card = if 1 ≤ c then colH (pEnd P.mu) c else r - colH (pEnd P.mu) c) (i : Fin N) :
    ((((if 1 ≤ c ∧ colH (P.mu i.succ) c = r then 1 else 0) -
        (if c ≤ 0 ∧ colH (P.mu i.succ) c < r then 1 else 0) : ℤ)) : WithTop ℤ)
      ≤ valS LL {j | j ≤ i} (Kcol (KK O) P.mu c N J) := by sorry
