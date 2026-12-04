-- Prove2me | Theorems.hex_6c.hex_b0.Thm_Formalism_MainNotions_N_K_Font_dR_of_wp
-- name    : Formalism.MainNotions.N.K.Font.dR_of_wp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:47:26.872483+00:00
-- url     : https://prove2.me/theorems/6cb0986b-6a73-5132-9522-053c62efd77c
-- title:
--   Font: d R of wp
-- statement:
--   The Font construction uses the d R of wp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L271-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L271-L285

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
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
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions
variable {D : D7} (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)

theorem Formalism.MainNotions.N.K.Font.dR_of_wp (hF : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i) (hG2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π) (hDec : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π)
    (hCont : TruncatedSeriesCountingIdentities.FamilyContinuous i r) (hρ : Continuous fun g => rhoO D.nd i ρ π g)
    {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i))
    {V : Type} [AddCommGroup V] [Module (Br.LL D.nbr i w hw) V] [Module ℚ_[D.nd.l i] V]
    [IsScalarTower ℚ_[D.nd.l i] (Br.LL D.nbr i w hw) V]
    (ρ' : Representation (Br.LL D.nbr i w hw) (Br.G D.nbr i w hw) V)
    (e : V ≃ₗ[Br.LL D.nbr i w hw] (Fin D.R.r → Br.LL D.nbr i w hw))
    (he : ∀ g x, e (ρ' g x) = matRep (Br.loc D.nbr i w hw (WpO D.nd i ρ π)) g (e x)) :
    IsDR (Br.PD D.loc D.nbr i w hw) ρ' := by sorry
