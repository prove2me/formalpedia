-- Prove2me | Theorems.hex_b6.hex_58.Thm_CompanionTheory_NFCpt_nfDomPtwC_of_cut
-- name    : CompanionTheory.NFCpt.nfDomPtwC_of_cut
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:18:37.618409+00:00
-- url     : https://prove2.me/theorems/b65863e6-4ad7-5262-be1c-707d7ab0348b
-- title:
--   NFCpt: nf Dom Ptw C of cut
-- statement:
--   The NFCpt construction uses the nf Dom Ptw C of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFCoreC.lean#L318-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFCoreC.lean#L318-L446

import Definitions.hex_f2.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFDomS
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_d2.hex_ee.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFCoreC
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

theorem CompanionTheory.NFCpt.nfDomPtwC_of_cut (hU : NFUnfoldTop) (hV : NFVMul) (hC : NFCutSup) (hL : NFLeibV) (hN : NFCoreNC)
    (hE : NFEmptyOps) : NFDomPtwC := by sorry
