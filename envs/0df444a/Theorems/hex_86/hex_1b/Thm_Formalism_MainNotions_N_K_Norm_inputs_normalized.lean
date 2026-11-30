-- Prove2me | Theorems.hex_86.hex_1b.Thm_Formalism_MainNotions_N_K_Norm_inputs_normalized
-- name    : Formalism.MainNotions.N.K.Norm.inputs_normalized
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:05:19.934017+00:00
-- url     : https://prove2.me/theorems/861bd5bb-bef7-5b7f-bd4e-12345e48b842
-- title:
--   Norm: inputs normalized
-- statement:
--   The Norm construction uses the inputs normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/DesignNormalizedOfAdmitted.lean#L338-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/DesignNormalizedOfAdmitted.lean#L338-L344

import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Definitions.hex_c4.hex_ef.Def_Formalism_AdmissibleDesigns_DesignOfAdmittedObjects
import Definitions.hex_e7.hex_75.Def_Formalism_AdmissibleDesigns_DesignNormalizedOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.MainNotions.N
  Formalism.MainNotions.N.RepresentationBoundsCohomology Formalism.MainNotions.N.RepresentationBoundsCohomology.J8
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical

theorem Formalism.MainNotions.N.K.Norm.inputs_normalized (hA : LargeLevelLemmas.admitted i r ρ π) (hZ : π ∈ D.nd.Z i) :
    NormAt D.nd (rN i r ρ π) ρ π ∧
      (∀ (γ : GE D.nd) (k : ℕ), (fun x : D.nd.X i => ((rO D.nd i (rN i r ρ π) x γ).charpolyRev).coeff k) ∈ D.nd.T i) ∧
      Submodule.span (kk D.nd i) (Set.range (mapM (IsLocalRing.residue (D.nd.O i)) (rhoO D.nd i ρ π))) = ⊤ ∧
      InertiaElementIdempotentChoice D.nd (rN i r ρ π) π := by sorry
