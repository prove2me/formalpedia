-- Prove2me | Theorems.hex_91.hex_07.Thm_Formalism_MainNotions_N_K_QS_locQ
-- name    : Formalism.MainNotions.N.K.QS.locQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:40:21.93451+00:00
-- url     : https://prove2.me/theorems/91075c7c-9866-59f5-8db9-b91e91ea01e2
-- title:
--   QS: loc Q
-- statement:
--   The QS construction uses the loc Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CharacterTrivialWhereLattice.lean#L239-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CharacterTrivialWhereLattice.lean#L239-L330

import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_cc.hex_01.Def_Formalism_AdmissibleDesigns_CharacterTrivialWhereLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.QS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  [∀ k, IsScalarTower Dd.T' Dd.R' (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]

theorem Formalism.MainNotions.N.K.QS.locQ (hE : Ev r π Dd) (hN : RepresentationBoundsCohomology.NormAt D.nd r ρ π) (hG5 : TruncatedSeriesCountingIdentities.admG5 i r) (h5x : TruncatedSeriesCountingIdentities.TameGeneratorConditions i)
    (hQP : QPow i) (c' : Fin D.R.t) :
    ∀ w ∈ qsN i dc, Fpos i dc Dd c'.succ w = unrH1 (resU i dc Dd c'.succ w) (I i dc w) ∧ γQ i dc w ∈ I i dc w ∧
      (Dd.r (γQ i dc w : GE D.nd) - 1) * (Dd.r (γQ i dc w : GE D.nd) - algebraMap Dd.T' Dd.R' (ζ i dc Dd w)) = 0 ∧
      ((Dd.χ (γQ i dc w : GE D.nd) : Dd.T'ˣ) : Dd.T') = ζ i dc Dd w ∧
      (∀ g ∈ I i dc w, Dd.r (g : GE D.nd) = Dd.r (γQ i dc w : GE D.nd) ^ nQ i dc w g ∧
        Dd.χ (g : GE D.nd) = Dd.χ (γQ i dc w : GE D.nd) ^ nQ i dc w g) ∧
      (∀ g ∈ I i dc w, ∀ m : Mc i Dd c'.succ, uElt Dd.r Dd.χ (g : GE D.nd) • m = m) ∧
      (∀ m : Mc i Dd c'.succ, Dd.r (γQ i dc w : GE D.nd) • m = ζO i dc w • m) := by sorry
