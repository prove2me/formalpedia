-- Prove2me | Theorems.hex_a5.hex_cb.Thm_GlobalTheory_ThK_Dbl_dbl_main
-- name    : GlobalTheory.ThK.Dbl.dbl_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:39:07.776797+00:00
-- url     : https://prove2.me/theorems/a5cb003a-4d18-5176-a59b-13cdb3be1791
-- title:
--   Dbl: dbl main
-- statement:
--   The Dbl construction uses the dbl main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RatEquiv.lean#L169-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RatEquiv.lean#L169-L214

import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
import Definitions.hex_82.hex_aa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxSecX
import Definitions.hex_a6.hex_d2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RatEquiv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a b : ℕ} {JA : Matrix (Fin a) (Fin a) E} {JB : Matrix (Fin b) (Fin b) E} {κ : Type} [Fintype κ]
  {d : Darboux (symp (R := AF F) (cA σ) (-1) (incM F JA) (incM F JB)) κ}
  {dd : Darboux (symp (R := AF F) (cA σ) (-1) (incM F JA) (dbl (incM F JB))) (κ ⊕ κ)} {ψ : AddChar (AF F) ℂ}
  {χ : Chr F E} {om : UG (cA σ) (incM F JB) →* Module.End ℂ ((κ → AF F) → ℂ)}
  {omd : UG (cA σ) (dbl (incM F JB)) →* Module.End ℂ ((κ ⊕ κ → AF F) → ℂ)}

theorem GlobalTheory.ThK.Dbl.dbl_main {A : Spc F E a} {Y : Spc F E b} {d : Darboux (symp (R := AF F) (cA σ) (-1) (incM F A.J) (incM F Y.J)) κ}
    {d' : Darboux (symp (R := AF F) (cA σ) (-1) (incM F Y.J) (incM F A.J)) κ} {χ χ' : Chr F E} {om om'}
    (hψ : IsStd ψ) (h2 : Module.finrank F E = 2) (hκ : Fintype.card κ = a * b) (hA : A.J.det ≠ 0) (hY : Y.J.det ≠ 0)
    (hχ : Continuous χ') (hc : ∀ x, ∃ y z, d.e (incM F x) = (rt y, rt z)) (ht : ∀ x, d'.e xᵀ = d.e x)
    (hw : IsUWeilB (cA σ) (adeleClass F) ψ (-1) (incM F A.J) (incM F Y.J) d χ om)
    (hw' : IsUWeilB (cA σ) (adeleClass F) ψ (-1) (incM F Y.J) (incM F A.J) d' χ' om') :
    ∃ dd om₂ S, IsDbl (σ := σ) (A := A) (Y := Y) (κ := κ ⊕ κ) ψ dd χ om₂ S (lD F κ) ∧
      IsDblCoord (cA σ) (-1) (incM F A.J) (incM F Y.J) d dd ∧ ∀ φ ∈ schA F κ, ∀ φ' ∈ schA F κ,
        (∀ g, S g (boxFun φ (star φ')) = boxFun (om' g φ) (star (om' g φ'))) ∧ ∀ h h' x, IsEmb h h' x →
          detInv χ h' • om₂ x (boxFun φ (star φ')) = boxFun (om h φ) (star (om h' φ')) := by sorry
