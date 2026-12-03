-- Prove2me | Theorems.hex_94.hex_de.Thm_Formalism_MainNotions_N_KLift_liftCol_eve_Dd
-- name    : Formalism.MainNotions.N.KLift.liftCol_eve_Dd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:45:21.117614+00:00
-- url     : https://prove2.me/theorems/94deeee0-cd17-58be-881a-d4c3116f905a
-- title:
--   KLift: lift Col eve Dd
-- statement:
--   The KLift construction uses the lift Col eve Dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L798-L821
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L798-L821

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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))

theorem Formalism.MainNotions.N.KLift.liftCol_eve_Dd (eR : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (hA : TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc eR) (hG : K.SelfGood i)
    (hC : TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r)
    {T : Subalgebra (D.nd.O i) (D.nd.X i → D.nd.O i)} {π : D.nd.X i} {ε : GE D.nd →* (D.nd.O i)ˣ}
    {g0 : GE D.nd} {eB e₁ s : D.nd.X i → Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)}
    (hD : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingDef (D.nd.O i) T (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) ε g0 eB e₁ s Dd)
    {Pe L V : Type} [AddCommGroup Pe] [Module Dd.R' Pe] [Module (D.nd.O i) Pe] [SMulCommClass Dd.R' (D.nd.O i) Pe]
    [Module.Finite (D.nd.O i) Pe] [Module.Free (D.nd.O i) Pe]
    [AddCommGroup L] [Module Dd.R' L] [Module (D.nd.O i) L] [SMulCommClass Dd.R' (D.nd.O i) L]
    [Module.Finite (D.nd.O i) L] [Module.Free (D.nd.O i) L]
    [AddCommGroup V] [Module Dd.R' V] [Module (D.nd.O i) V] [Module (FractionRing (D.nd.O i)) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V] [SMulCommClass Dd.R' (FractionRing (D.nd.O i)) V]
    (κ : Pe →ₗ[D.nd.O i] (Dd.X' → Matrix (Fin D.R.nV) (Fin D.R.nV) (FractionRing (D.nd.O i))))
    (hκ : Function.Injective κ)
    (hκa : ∀ (a : Dd.R') p, κ (a • p) = (a : Dd.X' → Matrix (Fin D.R.nV) (Fin D.R.nV) (FractionRing (D.nd.O i))) * κ p)
    (ince : Pe →ₗ[Dd.R'] Dd.R') (v₁ : L) (eve : Pe →ₗ[D.nd.O i] L) (heve : ∀ a, eve a = ince a • v₁)
    (hevs : Function.Surjective eve)
    (iL : L →ₗ[D.nd.O i] V) (hiL : Function.Injective iL) (hiLeq : ∀ (a : Dd.R') m, iL (a • m) = a • iL m)
    (hspL : ∀ v : V, ∃ c : D.nd.O i, c ≠ 0 ∧ ∃ m, iL m = c • v) :
    LiftCol i dc (Hfe₁ i dc Dd.r Dd.χ) (Ff i dc Dd.r Dd.χ iL)
      (fun l => Formalism.RepresentationBoundsCohomology.JL.mapH1 _ _ eve (Formalism.RepresentationBoundsCohomology.JL.ev_equiv Dd.r Dd.χ (Γn i dc (K.colIdx i dc l)) ince v₁ eve heve))
      (fun n => eR (K.plOf i dc n)) := by sorry
