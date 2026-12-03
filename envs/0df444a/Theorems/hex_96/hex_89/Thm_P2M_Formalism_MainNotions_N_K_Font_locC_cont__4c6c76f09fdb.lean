-- Prove2me | Theorems.hex_96.hex_89.Thm_P2M_Formalism_MainNotions_N_K_Font_locC_cont__4c6c76f09fdb
-- name    : P2M_Formalism_MainNotions_N_K_Font_locC_cont__4c6c76f09fdb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:47:28.113618+00:00
-- url     : https://prove2.me/theorems/96890480-8d73-5aa8-9e9e-98c5d41518a8
-- title:
--   P2 M Formalism Main Notions N K Font loc C cont  4c6c76f09fdb: P2 M Formalism Main Notions N K Font loc C cont  4c6c76f09fdb
-- statement:
--   The P2 M Formalism Main Notions N K Font loc C cont  4c6c76f09fdb construction uses the P2 M Formalism Main Notions N K Font loc C cont  4c6c76f09fdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L175-L180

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

theorem P2M_Formalism_MainNotions_N_K_Font_locC_cont__4c6c76f09fdb {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (hM : Continuous M)
    {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) :
    Continuous ⇑(TruncatedSeriesCountingIdentities.locC C M) := by sorry

alias «Formalism».«MainNotions».«N».«K».«Font».«locC_cont'» := P2M_Formalism_MainNotions_N_K_Font_locC_cont__4c6c76f09fdb
