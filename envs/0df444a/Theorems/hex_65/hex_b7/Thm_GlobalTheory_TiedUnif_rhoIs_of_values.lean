-- Prove2me | Theorems.hex_65.hex_b7.Thm_GlobalTheory_TiedUnif_rhoIs_of_values
-- name    : GlobalTheory.TiedUnif.rhoIs_of_values
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:42:11.064946+00:00
-- url     : https://prove2.me/theorems/65b768f8-336c-5f87-8050-a8fd689e01c3
-- title:
--   Tied Unif: rho Is of values
-- statement:
--   The Tied Unif construction uses the rho Is of values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L318-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L318-L340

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
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
variable {O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)}

theorem GlobalTheory.TiedUnif.rhoIs_of_values (t : FWTie T R κ v₀) (he : R.models_HW) (hw : R.models_gW) (hr : RhoGeo t O) {i : Fin D.R.m}
    {σ : D.what₂.LL →+* ℂ} (hn : ¬ Subsingleton (R.HW i σ).H) {v : (R.MW i σ).Vec} (hv : IsUnitV v)
    {φ : T.R ((i : ℕ) + 1) → GA D (Wc D i) → ℂ} (hφ : ∀ f : Cu T κ i, evAt R i σ v (t.jK i σ f) = φ f)
    (hq : ∀ g k, IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) k →
      ∀ f ∈ T.cuspA ((i : ℕ) + 1) (wtA (κ i)) (κ i).n,
        actLev T.Q.c (O i).lev2 g f ∈ T.cuspA ((i : ℕ) + 1) (wtA (κ i)) (κ i).n ∧
        ∀ h, φ (actLev T.Q.c (O i).lev2 g f) h = σ (((R.FW i).chi g : D.what₂.LLˣ) : D.what₂.LL) * φ f (h * k)) :
    RhoIs σ ((R.FW i).j σ) (R.HW i σ).e (actW R i σ) (R.FW i).chi (R.FW i).ρ := by sorry
