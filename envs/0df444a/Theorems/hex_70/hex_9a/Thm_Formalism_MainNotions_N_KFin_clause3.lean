-- Prove2me | Theorems.hex_70.hex_9a.Thm_Formalism_MainNotions_N_KFin_clause3
-- name    : Formalism.MainNotions.N.KFin.clause3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:40:42.504431+00:00
-- url     : https://prove2.me/theorems/709a4e18-e093-55fe-937f-389f83e166f6
-- title:
--   KFin: clause3
-- statement:
--   The KFin construction uses the clause3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L315-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L315-L328

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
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
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N Formalism.RepresentationBoundsCohomology.SF NumberField IsDedekindDomain
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
variable (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)

theorem Formalism.MainNotions.N.KFin.clause3 (l : K.Col i dc) (z : coZ1s (ρM i dc Dd l)) (x : Fin (jr i dc ρ π (K.colIdx i dc l)) → KO (D.nd.O i))
    (hz : ∀ g : ↥(Γc i dc l), (z : ↥(Γc i dc l) → blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk 0) g =
      ∑ a, tensr i Dd (κ i dc Dd ρ π l a g) (x a)) :
    Submodule.mkQ _ z ∈ KHf.F0col i dc (K.colIdx i dc l) (ρV i dc Dd l) (ρM i dc Dd l) (qVr i Dd) := by sorry
