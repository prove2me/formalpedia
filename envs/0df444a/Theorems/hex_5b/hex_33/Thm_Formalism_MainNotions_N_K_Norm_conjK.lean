-- Prove2me | Theorems.hex_5b.hex_33.Thm_Formalism_MainNotions_N_K_Norm_conjK
-- name    : Formalism.MainNotions.N.K.Norm.conjK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:40:08.667284+00:00
-- url     : https://prove2.me/theorems/5b33fa23-1d3b-5825-b891-49f53a047598
-- title:
--   Norm: conj K
-- statement:
--   The Norm construction uses the conj K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L259-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L259-L266

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical

theorem Formalism.MainNotions.N.K.Norm.conjK (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (x : D.nd.X i) :
    IsConjM (fun g => (rO D.nd i r x g).map (toK D.nd i))
      (fun g => (rO D.nd i (rN i r ρ π) x g).map (toK D.nd i)) := by sorry
