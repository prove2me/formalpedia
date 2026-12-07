-- Prove2me | Theorems.hex_5c.hex_44.Thm_GlobalTheory_ThK_Dbl_dbl_emb
-- name    : GlobalTheory.ThK.Dbl.dbl_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:39:11.303456+00:00
-- url     : https://prove2.me/theorems/5c44a55a-3f62-51e5-a1fe-279e007e0672
-- title:
--   Dbl: dbl emb
-- statement:
--   The Dbl construction uses the dbl emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RatEquiv.lean#L128-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RatEquiv.lean#L128-L143

import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
import Definitions.hex_82.hex_aa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxSecX
import Definitions.hex_a6.hex_d2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RatEquiv
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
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

theorem GlobalTheory.ThK.Dbl.dbl_emb (hψ : IsStd ψ) (hJ : JB.det ≠ 0) (h : IsDblCoord (cA σ) (-1) (incM F JA) (incM F JB) d dd)
    (hw : IsUWeilSplit (cA σ) (adeleClass F) ψ (-1) (incM F JA) (dbl (incM F JB)) dd χ (diagCols (Fin b)) omd)
    (ho : IsUSplitting (adeleClass F) ψ d (actB (cA σ)) om)
    (hr : ∀ (g : UA σ JB) (gd : UG (cA σ) (dbl (incM F JB))), gd.1.1 = Matrix.fromBlocks g.1.1 0 0 1 →
      ∀ φ₁ ∈ schA F κ, ∀ φ₂ ∈ schA F κ, omd gd (boxFun φ₁ φ₂) = boxFun (om g φ₁) φ₂)
    {g g' : UA σ JB} {x : UG (cA σ) (dbl (incM F JB))} (hx : x.1.1 = Matrix.fromBlocks g.1.1 0 0 g'.1.1)
    {φ φ'} (hφ : φ ∈ schA F κ) (hφ' : φ' ∈ schA F κ) :
    (((χ (Matrix.GeneralLinearGroup.det g'.1))⁻¹ : Circle) : ℂ) • omd x (boxFun φ (star φ')) =
      boxFun (om g φ) (star (om g' φ')) := by sorry
