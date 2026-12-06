-- Prove2me | Theorems.hex_b8.hex_ca.Thm_DiscreteGroups_T1_G_map_PhiU
-- name    : DiscreteGroups.T1.G.map_PhiU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:18:31.718522+00:00
-- url     : https://prove2.me/theorems/b8cab280-2238-5d79-af26-cc9eb8fd6e4d
-- title:
--   G: map Phi U
-- statement:
--   The G construction uses the map Phi U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/ThetaAMulPhiU.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/ThetaAMulPhiU.lean#L17-L21

import Definitions.hex_cb.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_PowerBoundFastDecay
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjOpInvolutive
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_a6.hex_b2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ThetaAMulPhiU
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.ContraPair
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G

theorem DiscreteGroups.T1.G.map_PhiU {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) (a : ℕ) :
    GeneralLinearGroup.map p (PhiU a R) = PhiU a S := by sorry
