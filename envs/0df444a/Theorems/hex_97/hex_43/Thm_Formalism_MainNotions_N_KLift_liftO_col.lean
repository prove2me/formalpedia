-- Prove2me | Theorems.hex_97.hex_43.Thm_Formalism_MainNotions_N_KLift_liftO_col
-- name    : Formalism.MainNotions.N.KLift.liftO_col
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:45:15.490482+00:00
-- url     : https://prove2.me/theorems/97430814-d6af-550e-8415-5f04cae8f073
-- title:
--   KLift: lift O col
-- statement:
--   The KLift construction uses the lift O col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L355-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L355-L382

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))

theorem Formalism.MainNotions.N.KLift.liftO_col (eR : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (hA : TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc eR) (hG : K.SelfGood i)
    {n : ℕ} (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) (hc : K.plOf i dc n ∈ dc.col)
    {P Q VP VQ : Type} [AddCommGroup P] [Module (D.nd.O i) P] [AddCommGroup Q] [Module (D.nd.O i) Q]
    [AddCommGroup VP] [Module (FractionRing (D.nd.O i)) VP] [Module (D.nd.O i) VP]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) VP]
    [AddCommGroup VQ] [Module (FractionRing (D.nd.O i)) VQ] [Module (D.nd.O i) VQ]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) VQ]
    [Module.Finite (D.nd.O i) P] [Module.Free (D.nd.O i) P] [Module.Finite (D.nd.O i) Q] [Module.Free (D.nd.O i) Q]
    {ρP : Representation (D.nd.O i) ↥(Γn i dc n) P} {ρQ : Representation (D.nd.O i) ↥(Γn i dc n) Q}
    {ρVP : Representation (D.nd.O i) ↥(Γn i dc n) VP} {ρVQ : Representation (D.nd.O i) ↥(Γn i dc n) VQ}
    {jP : P →ₗ[D.nd.O i] VP} {jQ : Q →ₗ[D.nd.O i] VQ}
    (hjP : Function.Injective jP) (hjQ : Function.Injective jQ)
    (hjeqP : ∀ γ m, jP (ρP γ m) = ρVP γ (jP m)) (hjeqQ : ∀ γ m, jQ (ρQ γ m) = ρVQ γ (jQ m))
    (hspP : ∀ v : VP, ∃ c : D.nd.O i, c ≠ 0 ∧ ∃ m, jP m = c • v)
    (hspQ : ∀ v : VQ, ∃ c : D.nd.O i, c ≠ 0 ∧ ∃ m, jQ m = c • v)
    {ev : P →ₗ[D.nd.O i] Q} {f0 : VP →ₗ[D.nd.O i] VQ}
    (hf0 : ∀ γ v, f0 (ρVP γ v) = ρVQ γ (f0 v)) (hcomm : ∀ m, f0 (jP m) = jQ (ev m))
    (hev : IsEquivMap ρP ρQ ev) (hevs : Function.Surjective ev)
    (hcP : ∀ x, Continuous fun g => repL (eK (D.nbr i _ hn)) ρVP (Br.iota D.nbr i _ hn) g x)
    (hsP : Formalism.MainNotions.N.IsSubquotOfSums (repL (eK (D.nbr i _ hn)) ρVP (Br.iota D.nbr i _ hn))
      (fun x : D.nd.X i => ⇑(TruncatedSeriesCountingIdentities.locC (TruncatedSeriesCountingIdentities.CoefExt.self i _ hn) (rTwO D.nd i r x)))) :
    Formalism.RepresentationBoundsCohomology.JL.LiftO (D.nd.l i) (finiteClassesCocyclesMap i dc n ρVP ρP jP) (finiteClassesCocyclesMap i dc n ρVQ ρQ jQ)
      (Formalism.RepresentationBoundsCohomology.JL.mapH1 ρP ρQ ev hev) (eR (K.plOf i dc n)) := by sorry
