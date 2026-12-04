-- Prove2me | Theorems.hex_4a.hex_1a.Thm_CompanionTheory_NFCpt_nfDomPtwC_of_open
-- name    : CompanionTheory.NFCpt.nfDomPtwC_of_open
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:19:01.390452+00:00
-- url     : https://prove2.me/theorems/4a1a78f6-7906-5c50-9a72-ff744a7c84a7
-- title:
--   NFCpt: nf Dom Ptw C of open
-- statement:
--   The NFCpt construction uses the nf Dom Ptw C of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFCoreC.lean#L448-L450
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFCoreC.lean#L448-L450

import Definitions.hex_f2.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFDomS
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_d2.hex_ee.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFCoreC
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.NFCpt
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
noncomputable section

theorem CompanionTheory.NFCpt.nfDomPtwC_of_open (hT : NFTieHatC) (hH : NFHatProdKBS) : NFDomPtwC := by sorry
