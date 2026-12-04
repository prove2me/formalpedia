-- Prove2me | Theorems.hex_a2.hex_78.Thm_GlobalTheory_ConjLiftCounterexample_gram_of_conjAt
-- name    : GlobalTheory.ConjLiftCounterexample.gram_of_conjAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:23:40.12259+00:00
-- url     : https://prove2.me/theorems/a278e645-216e-5cda-8fdb-491a5807c148
-- title:
--   Conj Lift Counterexample: gram of conj At
-- statement:
--   The Conj Lift Counterexample construction uses the gram of conj At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/PhaseBreaksTargetParts.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/PhaseBreaksTargetParts.lean#L29-L37

import Mathlib
import Definitions.hex_b8.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilGramSignature
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_PhaseBreaksTargetParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open GlobalTheory GlobalTheory.ConjLiftCounterexample
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m}
  {σ : D.what₂.LL →+* ℂ}
set_option maxHeartbeats 2000000

theorem GlobalTheory.ConjLiftCounterexample.gram_of_conjAt {ph : ℂ} {c₀ : VsV D i D.what₂.LL →ₛₗ[D.what₂.embLL] (R.cV i).W} (h : ConjAt R i σ ph c₀)
    {μ' η' : (AE D)ˣ →* Circle} {c : CoefA (Vc D i)} {c₁ : VsV D i D.what₂.LL →ₛₗ[σ] c.W}
    {H : HMod (Bridge.Gf (Vc D i) → c.W)} {j : A.fam.amb.FL i A.μ0 →ₛₗ[σ] H.H} {th : H.H →ₗ[ℂ] (R.HW i σ).H}
    (hd : IsConjDatum R i σ c₀ μ' η' c c₁ H j th) {x x' : A.fam.amb.FL i A.μ0} {y y' : Fin (R.nW i) → D.what₂.LL}
    (hy : IsRatLift R i ph x y) (hy' : IsRatLift R i ph x' y') :
    @inner ℂ (R.HW i σ).H _ ((R.FW i).j σ y) ((R.FW i).j σ y') = @inner ℂ (R.HW i σ).H _ (th (j x)) (th (j x')) := by sorry
