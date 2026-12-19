-- Prove2me | Theorems.hex_ce.hex_4f.Thm_GlobalTheory_HeightCounting_Up_CopyEx_exists_cp
-- name    : GlobalTheory.HeightCounting.Up.CopyEx.exists_cp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T07:32:09.411054+00:00
-- url     : https://prove2.me/theorems/ce4fbf52-12ce-56ad-b308-bdd50a055c6e
-- title:
--   Copy Ex: exists cp
-- statement:
--   The Copy Ex construction uses the exists cp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EnlargedBaseLb2Transport.lean#L101-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EnlargedBaseLb2Transport.lean#L101-L237

import Mathlib
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaPsi
import Definitions.hex_59.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtTwistedPlaces
import Definitions.hex_0d.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThirdLevelOfGoodTwists
import Definitions.hex_3b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseLb2Transport
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_bb.hex_4a.Thm_Formalism_MainNotions_G_Joints_KP_br
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e1.hex_a9.Thm_GlobalTheory_AbPackage_exists_cp
import Theorems.hex_e3.hex_46.Thm_GlobalTheory_AlgTower_exists_cp
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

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

theorem GlobalTheory.HeightCounting.Up.CopyEx.exists_cp (D : D7) {R : Ranks} {H : Host R} {r : Rows.Data R} [NumberField r.LL] [StarRing r.LL]
    {L : IntermediateField ℚ r.LL} (N : NData R H r) (hR : D.R = R) (hH : HEq D.host H) (h1 : HEq D.nd.Om N.Om)
    (h2 : HEq D.nd.instOm N.instOm) (h3 : HEq D.nd.algOm N.algOm) (h4 : HEq D.nd.plOm N.plOm) (h5 : HEq D.nd.PlG N.PlG)
    (hE : IsEmpty N.Loc) (e : ↥L ≃+* ↥D.LL0)
    (hs : ∀ x y : L, (y : r.LL) = star (x : r.LL) → (e y : D.what₂.LL) = star (e x : D.what₂.LL)) :
    ∃ (X : NTw R H r L N) (Y : NExp R H r L N X) (_ : NTh R H r L N X Y)
      (br : ∀ (i : X.Tw) (w : PlE H), w ∈ placesOver H.E (X.l i) →
        LocBridge (X.l i) H.E N.Om (Dec (F := H.E) (N.plOm.1 w)) (X.O0 i)),
      (∀ (i : X.Tw) (w : PlE H) (hw : w ∈ placesOver H.E (X.l i)) (x : N.Om), x ∈ N.plOm.1 w ↔ ‖(br i w hw).j x‖ ≤ 1) ∧
        HEq D.ntwbr br ∧ Cp D e X Y := by sorry
