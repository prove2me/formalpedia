-- Prove2me | Theorems.hex_bc.hex_96.Thm_Formalism_MainNotions_N_K_Norm_phiC_zero
-- name    : Formalism.MainNotions.N.K.Norm.phiC_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:16.622508+00:00
-- url     : https://prove2.me/theorems/bc96f41e-811e-4b35-b7d3-b25faa07ac8b
-- title:
--   Norm: phi C zero
-- statement:
--   The Norm construction uses the phi C zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/DesignNormalizedOfAdmitted.lean#L123-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/DesignNormalizedOfAdmitted.lean#L123-L139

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

theorem Formalism.MainNotions.N.K.Norm.phiC_zero {P Q : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)} :
    (phiC i π P Q 0 π).map (toK D.nd i) = P * ((0 : D.nd.X i → MatN D.nd i) π).map (toK D.nd i) * Q ∧
      phiC i π P Q 0 = 0 := by sorry
