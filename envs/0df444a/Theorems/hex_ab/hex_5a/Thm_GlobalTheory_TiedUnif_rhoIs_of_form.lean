-- Prove2me | Theorems.hex_ab.hex_5a.Thm_GlobalTheory_TiedUnif_rhoIs_of_form
-- name    : GlobalTheory.TiedUnif.rhoIs_of_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:17:10.495291+00:00
-- url     : https://prove2.me/theorems/ab5a688a-6f15-5d2d-9140-abdbf95a9b21
-- title:
--   Tied Unif: rho Is of form
-- statement:
--   The Tied Unif construction uses the rho Is of form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L149-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L149-L157

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C]
  {WL : Type} [AddCommGroup WL] [Module L WL] [Module K WL] [IsScalarTower K L WL]
  {W : (L →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)] {G : Type} [Group G]
variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem GlobalTheory.TiedUnif.rhoIs_of_form (F : FormsL L K WL W G) (h : F.IsKsForm) (e : C ≃ₗ[K] F.WK) (σ : L →+* ℂ) (E : W σ →ₗ[ℂ] X)
    (act : G → X →ₗ[ℂ] X) (chi : G →* Lˣ) (ρ : G →* (WL →ₗ[L] WL))
    (hf : ∀ g (f : C), E (F.j σ (ρ g (e f : WL))) = σ ((chi g : Lˣ) : L) • act g (E (F.j σ (e f : WL)))) :
    RhoIs σ (F.j σ) E act chi ρ := by sorry
