-- Prove2me | Theorems.hex_54.hex_9c.Thm_PositivityTheory_ThKCT_Ker_isEv_comp
-- name    : PositivityTheory.ThKCT.Ker.isEv_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:07.960017+00:00
-- url     : https://prove2.me/theorems/549c4320-6dcb-529a-9c68-e9b604b74df6
-- title:
--   Ker: is Ev comp
-- statement:
--   The Ker construction uses the is Ev comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerPol.lean#L198-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerPol.lean#L198-L241

import Definitions.hex_c8.hex_22.Def_Development_WeilBound_ThetaLifts_SmallCones_KerGeo
import Definitions.hex_20.hex_21.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MCSpan
import Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open GlobalTheory.Doubling (absE)
open Matrix (vecMulVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {H : Plane E n n₁} {H' : Plane E d d₁} {ε ε' : ℤ}
variable {M : Model σ X W} {M₁ : Model σ X₁ W₁} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}

theorem PositivityTheory.ThKCT.Ker.isEv_comp {n₂ d₂ : ℕ} {X₂ : Spc F E n₂} {W₂ : Spc F E d₂} {M₂ : Model σ X₂ W₂} (hψ : IsStd B.ψ) (hM : M.IsGood B.ψ)
    (hM₁ : M₁.IsGood B.ψ) (hM₂ : M₂.IsGood B.ψ) {ι ι' I κ κ' J} {e₂ : Fn F n₁ d₁ →ₗ[ℂ] Fn F n₂ d₂} (he : IsEv B M M₁ ι ι' I e)
    (he₂ : IsEv B M₁ M₂ κ κ' J e₂) (hne : ∃ Φ ∈ schA F (Fin n × Fin d), e₂ (e Φ) ≠ 0) {K : Set (Ten F E n d)}
    (hK : ∀ u ∈ K, u ∈ I ∨ ∃ w ∈ J, u = incM F ι * w * (incM F ι')ᵀ) : IsEv B M M₂ (ι * κ) (ι' * κ') K (e₂ ∘ₗ e) := by sorry
