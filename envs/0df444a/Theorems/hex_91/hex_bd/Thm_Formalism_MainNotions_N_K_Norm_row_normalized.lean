-- Prove2me | Theorems.hex_91.hex_bd.Thm_Formalism_MainNotions_N_K_Norm_row_normalized
-- name    : Formalism.MainNotions.N.K.Norm.row_normalized
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:29:42.520987+00:00
-- url     : https://prove2.me/theorems/91bd1fea-152f-5f70-a1ac-920739138bf5
-- title:
--   Norm: row normalized
-- statement:
--   The Norm construction uses the row normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L447-L453
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/GlobalIndexTheoremPlacesOfRNAdm.lean#L447-L453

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

theorem Formalism.MainNotions.N.K.Norm.row_normalized (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (dc : TruncatedSeriesCountingIdentities.Decl D i)
    (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) (h : TruncatedSeriesCountingIdentities.LengthBoundAtPlaces i r ρ π dc lenRow) :
    TruncatedSeriesCountingIdentities.LengthBoundAtPlaces i (rN i r ρ π) ρ π dc lenRow := by sorry
