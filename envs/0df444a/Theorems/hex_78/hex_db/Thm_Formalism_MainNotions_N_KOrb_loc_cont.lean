-- Prove2me | Theorems.hex_78.hex_db.Thm_Formalism_MainNotions_N_KOrb_loc_cont
-- name    : Formalism.MainNotions.N.KOrb.loc_cont
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:45:25.609413+00:00
-- url     : https://prove2.me/theorems/78db59fa-5839-51dc-9b20-230712f45936
-- title:
--   KOrb: loc cont
-- statement:
--   The KOrb construction uses the loc cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LocCont.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LocCont.lean#L28-L41

import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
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
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KOrb
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
  (π : D.nd.X i)

theorem Formalism.MainNotions.N.KOrb.loc_cont {k : ℕ} {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (hM : Continuous M) :
    Continuous ⇑(Br.loc D.nbr i w hw M) := by sorry
