-- Prove2me | Theorems.hex_d4.hex_f1.Thm_GlobalTheory_HeightCounting_Up_CopyEx_exists_copyN
-- name    : GlobalTheory.HeightCounting.Up.CopyEx.exists_copyN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T07:30:17.469326+00:00
-- url     : https://prove2.me/theorems/d4f1f7f0-cdce-5e4e-96dc-284da3c33470
-- title:
--   Copy Ex: exists copy N
-- statement:
--   The Copy Ex construction uses the exists copy N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EnlargedBaseLb2Transport.lean#L239-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EnlargedBaseLb2Transport.lean#L239-L270

import Mathlib
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaPsi
import Definitions.hex_59.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtTwistedPlaces
import Definitions.hex_0d.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThirdLevelOfGoodTwists
import Definitions.hex_3b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseLb2Transport
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.CopyEx
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Rows Formalism.MainNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TwInputs.Move
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem GlobalTheory.HeightCounting.Up.CopyEx.exists_copyN (D D' : D7) (hg : GlobalTheory.TwistChoice.SameGalois D.nd D'.nd) (hE : IsEmpty D'.nd.Loc)
    (ι : D.what₂.LL →+* D'.what₂.LL) (e : ↥D'.LL0 ≃+* ↥D.LL0) (hι : ∀ x, D'.what₂.embLL (ι x) = D.what₂.embLL x)
    (he : ∀ x : ↥D'.LL0, ι (e x : D.what₂.LL) = (x : D'.what₂.LL))
    (h0 : ∀ g g', HEq g g' → D.ntypes.e0.coeff g = D'.ntypes.e0.coeff g') (av : avPrimes D = avPrimes D')
    (sp : HEq D.sp D'.sp) (Tau : D.what₂.Tau = D'.what₂.Tau) (eTau : HEq D.eTau D'.eTau) (hc : HEq D.hc D'.hc)
    (u : D'.what₂.places.Pl → D.what₂.places.Pl) (hu : Function.Surjective u) (ht : ∀ v, TwistedAt D (u v) ↔ TwistedAt D' v)
    (hv : ∀ v (x : 𝓞 ↥D.LL0) (x' : 𝓞 ↥D'.LL0), e (x' : ↥D'.LL0) = (x : ↥D.LL0) →
      (0 < D.what₂.places.val (u v) ((x : ↥D.LL0) : D.what₂.LL) ↔ 0 < D'.what₂.places.val v ((x' : ↥D'.LL0) : D'.what₂.LL))) :
    ∃ N : TwNew D', CopyN D N ι e := by sorry
