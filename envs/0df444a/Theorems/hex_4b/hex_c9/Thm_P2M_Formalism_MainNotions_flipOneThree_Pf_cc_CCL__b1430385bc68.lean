-- Prove2me | Theorems.hex_4b.hex_c9.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_cc_CCL__b1430385bc68
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_cc_CCL__b1430385bc68
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:17.60089+00:00
-- url     : https://prove2.me/theorems/4bc91093-4b2e-5f9e-aad7-2c87db87d51c
-- title:
--   P2 M Formalism Main Notions flip One Three Pf cc CCL  b1430385bc68: P2 M Formalism Main Notions flip One Three Pf cc CCL  b1430385bc68
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf cc CCL  b1430385bc68 construction uses the P2 M Formalism Main Notions flip One Three Pf cc CCL  b1430385bc68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L316-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L316-L373

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_cc_CCL__b1430385bc68 {abelian₂ : Vsp R.Kf X₁ →ₗ[R.Kf] Vsp R.Kf X₂ →ₗ[R.Kf] Vsp R.Kf X} (hμ : IntB R abelian₂)
    (hA : Ar 1 X = Ar 1 X₁ + Ar 1 X₂) (hdom : IsDominant X₂) (hE : Elast X₂ = -Ar 1 X₂) (d : ℕ)
    (hd : Ar 1 X₂ = d) (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e) (y : Vsp R.Kf X₂)
    (hy1 : ((algebraMap R.O R.Kf R.w * algebraMap R.O R.Kf R.w) ^ Ar 1 X₂) • y ∈ HL (O := R.O) R.ι R.σ X₂ e.tgt)
    (hy2 : y ∈ Re p R.ι R.σ R.w 1 X₂ e) (t c₂ : ℕ) (hc : 2 * d ≤ c₂) :
    ∀ g ∈ CCL' R X t c₂ e, ((p : R.Kf) ^ (Ar 1 X - Ar 1 X₁)) • (g ∘ₗ abelian₂.flip y) ∈ CCL' R X₁ t (c₂ - 2 * d) e := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«cc_CCL'» := P2M_Formalism_MainNotions_flipOneThree_Pf_cc_CCL__b1430385bc68
