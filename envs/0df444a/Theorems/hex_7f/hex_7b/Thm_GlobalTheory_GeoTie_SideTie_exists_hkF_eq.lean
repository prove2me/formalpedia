-- Prove2me | Theorems.hex_7f.hex_7b.Thm_GlobalTheory_GeoTie_SideTie_exists_hkF_eq
-- name    : GlobalTheory.GeoTie.SideTie.exists_hkF_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:52:17.120701+00:00
-- url     : https://prove2.me/theorems/7f7bf64f-d557-5fc5-84ec-c03a05b5814b
-- title:
--   Side Tie: exists hk F eq
-- statement:
--   The Side Tie construction uses the exists hk F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyPtsOfReading.lean#L156-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyPtsOfReading.lean#L156-L171

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_7e.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyPtsOfReading
import Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
open Formalism.MainNotions.IntegralHeckeForms (HkIdx)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.GeoTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T1 : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T1 D.R.m} {T0 : CoreJ D} [Algebra T0.Q.c.F D.what₂.LL]
  {Rl : RealDat3 D A3 T0.Q.c.F} {cG : Formalism.L2.DIV.G0 Rl.Pg D.R.r ≃* G0g D.nd} {S : NX.RatDat D.ntw} (YS : NX.NExpRealS Rl cG S)
  {κ : ∀ j : Fin D.R.m, WeightFamilies.Wt D ((j : ℕ) + 1)} {v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec}
  (fw : FWTie T0 Rl.toRealDat κ v₀)
variable (T : NTh D.R D.host D.what₂ D.LL0 D.nd D.ntw D.nexp)
open GlobalTheory.GeoTie.SideTie
variable {YS fw T} {i : D.ntw.Tw} {j : Fin D.R.m} {b : Bool} (Z : SideTie YS fw T i j b)
include Z

theorem GlobalTheory.GeoTie.SideTie.exists_hkF_eq {k P} (h : HkIdx i k P) : ∃ s : T0.Q.c.F, ‖embC YS (T.iC i) b s‖ = 1 ∧
    ∀ (f : D.nexp.Fm i ((j : ℕ) + 1) b) (g : NX.Fm S i ((j : ℕ) + 1) b),
      (∀ (z : Pts YS (T.iC i) b ((j : ℕ) + 1)) (quot : HkKer P.asIdeal (charAt P) k z.1 → FrC YS (T.iC i) b ((j : ℕ) + 1)),
        (∀ C, IsHkQuot P.asIdeal (charAt P) k z.1 C (quot C)) →
          valAt YS fw j z.1 g = ∑ᶠ C, valAt YS fw j (quot C) (toK YS j b f)) →
      toK YS j b (D.nexp.hkF i _ b k P f) = sideK YS i b s • g := by sorry
