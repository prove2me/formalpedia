-- Prove2me | Theorems.hex_85.hex_47.Thm_PositivityTheory_ThKCT_Ker_comp_ne
-- name    : PositivityTheory.ThKCT.Ker.comp_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:48:35.372521+00:00
-- url     : https://prove2.me/theorems/8547023e-c176-53e5-921e-3d5a0d8aaf19
-- title:
--   Ker: comp ne
-- statement:
--   The Ker construction uses the comp ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerPol.lean#L179-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerPol.lean#L179-L194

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
variable {T : Type} [AddCommGroup T] [Module E T] [Module F T] [IsScalarTower F E T] {ι : Matrix (Fin n) (Fin n₁) E}
  {ι' : Matrix (Fin d) (Fin d₁) E} {I : Set (Ten F E n d)} {U : T →ₗ[E] Matrix (Fin n) (Fin d) E}

theorem PositivityTheory.ThKCT.Ker.comp_ne {n₀ d₀ : ℕ} {X₀ : Spc F E n₀} {W₀ : Spc F E d₀} {M₀ : Model σ X₀ W₀} (hP : PolT σ X W X₁ W₁ ι ι' I U)
    (hE : ThetaExp) (hB : B.IsGood σ) (hM₀ : M₀.IsGood B.ψ) (hM : M.IsGood B.ψ) (hM₁ : M₁.IsGood B.ψ) {κ κ' J}
    {e₀ : Fn F n₀ d₀ →ₗ[ℂ] Fn F n d} (he₀ : IsEv B M₀ M κ κ' J e₀) (he : IsEv B M M₁ ι ι' I e) :
    ∃ Φ ∈ schA F (Fin n₀ × Fin d₀), e (e₀ Φ) ≠ 0 := by sorry
