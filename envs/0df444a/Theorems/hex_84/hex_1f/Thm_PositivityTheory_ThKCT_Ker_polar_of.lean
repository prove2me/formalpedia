-- Prove2me | Theorems.hex_84.hex_1f.Thm_PositivityTheory_ThKCT_Ker_polar_of
-- name    : PositivityTheory.ThKCT.Ker.polar_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:55.466056+00:00
-- url     : https://prove2.me/theorems/841f4e47-abdb-5029-bbf4-e64fe25fadea
-- title:
--   Ker: polar of
-- statement:
--   The Ker construction uses the polar of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerGeo.lean#L204-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerGeo.lean#L204-L240

import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_bc.hex_5d.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneAd
import Definitions.hex_c8.hex_22.Def_Development_WeilBound_ThetaLifts_SmallCones_KerGeo
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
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

theorem PositivityTheory.ThKCT.Ker.polar_of {T : Type} [AddCommGroup T] [Module E T] [Module F T] [IsScalarTower F E T] [FiniteDimensional F T]
    {ι : Matrix (Fin n) (Fin n₁) E} {ι' : Matrix (Fin d) (Fin d₁) E} {I : Set (Ten F E n d)}
    (U Z : T →ₗ[E] Matrix (Fin n) (Fin d) E) (hI : ∀ t (a : AF F), a • incM F (Z t) ∈ I)
    (nd : ∀ t, (∀ t', hTens σ X.J W.J (Z t') (U t) = 0) → t = 0)
    (uu : ∀ t t', hTens σ X.J W.J (U t) (U t') = 0) (zz : ∀ t t', hTens σ X.J W.J (Z t) (Z t') = 0)
    (um : ∀ t (w : Ten F E n₁ d₁), hTens (cA σ) (incM F X.J) (incM F W.J) (incM F (U t)) (incM F ι * w * (incM F ι')ᵀ) = 0)
    (zm : ∀ t (w : Ten F E n₁ d₁), hTens (cA σ) (incM F X.J) (incM F W.J) (incM F (Z t)) (incM F ι * w * (incM F ι')ᵀ) = 0)
    (g : ιᵀ * X.J * ι.map σ = X₁.J) (g' : ι'ᵀ * W.J * ι'.map σ = W₁.J)
    (span : ∀ x, ∃ (a b : T) (x₁ : Matrix (Fin n₁) (Fin d₁) E), x = U a + Z b + ι * x₁ * ι'ᵀ) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) F T) (z : Fin m → Matrix (Fin n) (Fin d) E),
      Polar σ X W X₁ W₁ ι ι' I (fun j => U (b j)) z := by sorry
