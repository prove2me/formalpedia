-- Prove2me | Theorems.hex_94.hex_fb.Thm_GlobalTheory_ThK_Dbl_TC_const_of
-- name    : GlobalTheory.ThK.Dbl.TC.const_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:42.668801+00:00
-- url     : https://prove2.me/theorems/94fb6d76-86be-510a-b04c-86473157c378
-- title:
--   TC: const of
-- statement:
--   The TC construction uses the const of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConst.lean#L27-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConst.lean#L27-L63

import Definitions.hex_54.hex_88.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstMatch
import Definitions.hex_68.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstAn
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_8a.hex_11.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConst
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_49.hex_da.Thm_Formalism_L2_DIV_FamIn_const_of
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.ThKEst (GrpTop EpsOf FinVolU)
open PositivityTheory.ThKF (Unimod)
open PositivityTheory.KCo (SoSt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n' d : ℕ}
open GlobalTheory.ThK.Dbl.TC

theorem GlobalTheory.ThK.Dbl.TC.const_of (hL : LocDist) (hC : ConstOfGood) (hT : ThetaBasic) (h1 : GrpTop) (h2 : EpsOf) (h3 : FinVolU) (h4 : Unimod)
    (hS : SplitModel) {B : Base F E} {X : Spc F E n} {X' : Spc F E n'} {W : Spc F E d} {M : Model σ X W} {M' : Model σ X' W}
    {om : Rep σ X W} {om' : Rep σ X' W} {χ χ' χ₂ : Chr F E} {r s r₁ s₁ r' s' : ℕ} (p : IsPair B M χ (χ / χ') om r s r' s')
    (p' : IsPair B M' χ' χ₂ om' r₁ s₁ r' s') (e : Fin n ⊕ Fin n' ≃ Fin d) (hn : 2 ≤ n) (T : Finset (Pl F))
    (hne : ∀ v ∉ T, SplitsFully E v → ∃ t : E →ₐ[F] Fv F v, chrW (χ / χ') t (unifAt v) ≠ 1)
    (C : Fn F n' d →ₗ[ℂ] (UA σ W.J → ℂ)) (hr : ∀ Φ ∈ PolData B M', IsRapid (C Φ))
    (he : ∀ v (_ : E →ₐ[F] Fv F v), ∀ h ∈ UAt σ W (evFin F v), ∀ Φ ∈ PolData B M', om' (1, h) Φ ∈ PolData B M' ∧ C (om' (1, h) Φ) = fun x => C Φ (x * h))
    {μ : Measure (UA σ W.J)} {D : Set (UA σ W.J)} (hμ : μ.IsHaarMeasure) (hD : IsFundamentalDomain (ratU σ W.J) D μ) :
    ∀ Φ ∈ PolData B M', ∀ Ψ ∈ schA F _, ∀ g, th om μ D (C Φ) Ψ g = th om μ D (C Φ) Ψ 1 := by sorry
