-- Prove2me | Theorems.hex_a6.hex_67.Thm_Formalism_MainNotions_N_K_ShaT_coefChange_rec
-- name    : Formalism.MainNotions.N.K.ShaT.coefChange_rec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:50:08.605014+00:00
-- url     : https://prove2.me/theorems/a667c462-a75a-5845-a16e-cd04fcbd08c3
-- title:
--   Sha T: coef Change rec
-- statement:
--   The Sha T construction uses the coef Change rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoefChangeRec.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoefChangeRec.lean#L20-L21

import Definitions.hex_fd.hex_47.Def_Formalism_AdmissibleDesigns_SelmerMatchFinal
import Definitions.hex_3e.hex_99.Def_Formalism_AdmissibleDesigns_H1MapMemLocallyConstant
import Definitions.hex_92.hex_ff.Def_Formalism_AdmissibleDesigns_CoefChangeRec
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]

theorem Formalism.MainNotions.N.K.ShaT.coefChange_rec : CoefChange (D.nd.l i) (D.nd.O i) := by sorry
