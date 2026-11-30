-- Prove2me | Theorems.hex_63.hex_14.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_CCL
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_CCL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:58:40.921218+00:00
-- url     : https://prove2.me/theorems/63146f12-a212-592f-8afa-640bd151b8cb
-- title:
--   Pf: cc CCL
-- statement:
--   The Pf construction uses the cc CCL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L286-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L286-L305

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
variable {X₁ X₂ X : Fin n' → Fin (m + 1) → ℤ}
variable {R}

theorem Formalism.MainNotions.flipOneThree.Pf.cc_CCL (hIncl : DualHeightInclusion) {μ : Vsp R.Kf X₁ →ₗ[R.Kf] Vsp R.Kf X₂ →ₗ[R.Kf] Vsp R.Kf X} (hμ : IntB R μ)
    (hA : Ar 1 X = Ar 1 X₁ + Ar 1 X₂) (hdom : IsDominant X₂) (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e)
    (x : Vsp R.Kf X₂) (hx1 : x ∈ HL (O := R.O) R.ι R.σ X₂ e.src) (hx2 : x ∈ Re p R.ι R.σ R.w 1 X₂ e) (t c : ℕ) :
    ∀ F ∈ CCL R X₁ t c e, μ F x ∈ CCL R X t c e := by sorry
