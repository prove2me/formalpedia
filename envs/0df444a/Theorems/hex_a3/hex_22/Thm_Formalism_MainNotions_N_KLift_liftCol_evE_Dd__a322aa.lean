-- Prove2me | Theorems.hex_a3.hex_22.Thm_Formalism_MainNotions_N_KLift_liftCol_evE_Dd__a322aa
-- name    : Formalism.MainNotions.N.KLift.liftCol_evE_Dd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:45:23.10536+00:00
-- url     : https://prove2.me/theorems/a322aafa-5f65-5fe4-9e3c-52e8abf40ae2
-- title:
--   KLift: lift Col ev E Dd
-- statement:
--   The KLift construction uses the lift Col ev E Dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L823-L841
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L823-L841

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

theorem Formalism.MainNotions.N.KLift.liftCol_evE_Dd (eR : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (hA : TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc eR) (hG : K.SelfGood i)
    (hC : TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r)
    {T : Subalgebra (D.nd.O i) (D.nd.X i → D.nd.O i)} {π : D.nd.X i} {ε : GE D.nd →* (D.nd.O i)ˣ}
    {g0 : GE D.nd} {eB e₁ s : D.nd.X i → Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)}
    (hD : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingDef (D.nd.O i) T (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) ε g0 eB e₁ s Dd)
    (δO : D.nd.O i) [Module.Finite (D.nd.O i) ↥(Ideal.span {δO})] [Module.Free (D.nd.O i) ↥(Ideal.span {δO})]
    {PE : Type} [AddCommGroup PE] [Module Dd.R' PE] [Module (D.nd.O i) PE] [SMulCommClass Dd.R' (D.nd.O i) PE]
    [Module.Finite (D.nd.O i) PE] [Module.Free (D.nd.O i) PE]
    (κ : PE →ₗ[D.nd.O i] (Dd.X' → Matrix (Fin D.R.nV) (Fin D.R.nV) (FractionRing (D.nd.O i))))
    (hκ : Function.Injective κ)
    (hκa : ∀ (a : Dd.R') p, κ (a • p) = (a : Dd.X' → Matrix (Fin D.R.nV) (Fin D.R.nV) (FractionRing (D.nd.O i))) * κ p)
    (evE : PE →ₗ[D.nd.O i] ↥(Ideal.span {δO})) (hevE : ∀ g a, evE (uElt Dd.r Dd.χ g • a) = evE a)
    (hevs : Function.Surjective evE) :
    LiftCol i dc (Hfe₁ i dc Dd.r Dd.χ) (HfE₂ i dc δO)
      (fun l => Formalism.RepresentationBoundsCohomology.JL.mapH1 _ _ evE (Formalism.RepresentationBoundsCohomology.JL.ev_equiv_triv Dd.r Dd.χ (Γn i dc (K.colIdx i dc l)) evE hevE))
      (fun n => eR (K.plOf i dc n)) := by sorry
