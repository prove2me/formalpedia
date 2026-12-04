-- Prove2me | Theorems.hex_cb.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutBP_vector_multiplication_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.vector_multiplication_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:44:08.828706+00:00
-- url     : https://prove2.me/theorems/cbc6cd8a-94bf-5f98-af17-65a974d655c4
-- title:
--   Cut BP: vector multiplication holds
-- statement:
--   The Cut BP construction uses the vector multiplication holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopDomVMul.lean#L9-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopDomVMul.lean#L9-L45

import Definitions.hex_21.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomPtw
import Definitions.hex_1a.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomVMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.vector_multiplication_holds : NFVMul := by sorry
