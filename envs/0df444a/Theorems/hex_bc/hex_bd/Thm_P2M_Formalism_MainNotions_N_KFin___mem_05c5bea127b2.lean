-- Prove2me | Theorems.hex_bc.hex_bd.Thm_P2M_Formalism_MainNotions_N_KFin___mem_05c5bea127b2
-- name    : P2M_Formalism_MainNotions_N_KFin___mem_05c5bea127b2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:40:40.84348+00:00
-- url     : https://prove2.me/theorems/bcbd496c-a3da-5267-9183-b8d521391677
-- title:
--   P2 M Formalism Main Notions N KFin   mem 05c5bea127b2: P2 M Formalism Main Notions N KFin   mem 05c5bea127b2
-- statement:
--   The P2 M Formalism Main Notions N KFin   mem 05c5bea127b2 construction uses the P2 M Formalism Main Notions N KFin   mem 05c5bea127b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L295-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L295-L298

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

theorem P2M_Formalism_MainNotions_N_KFin___mem_05c5bea127b2 (l : K.Col i dc) a (g : ↥(Γc i dc l)) :
    κ i dc Dd ρ π l a g = (κz i dc Dd ρ π l a : ↥(Γc i dc l) → Lr i Dd) g := by sorry

alias «Formalism».«MainNotions».«N».«KFin».«κ_mem» := P2M_Formalism_MainNotions_N_KFin___mem_05c5bea127b2
