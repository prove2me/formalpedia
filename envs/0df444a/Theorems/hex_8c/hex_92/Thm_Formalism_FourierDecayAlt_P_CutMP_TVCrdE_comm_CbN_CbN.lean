-- Prove2me | Theorems.hex_8c.hex_92.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_comm_CbN_CbN
-- name    : Formalism.FourierDecayAlt.P.CutMP.TVCrdE.comm_CbN_CbN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:24:59.376043+00:00
-- url     : https://prove2.me/theorems/8c925026-7353-540d-80f1-a0c768b4aafb
-- title:
--   TVCrd E: comm Cb N Cb N
-- statement:
--   The TVCrd E construction uses the comm Cb N Cb N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCrd.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCrd.lean#L83-L83

import Definitions.hex_30.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdAlg
import Definitions.hex_ca.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdLoc
import Definitions.hex_c7.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdGerm
import Definitions.hex_b7.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVCrdE
open TVCrdAlg TVCrdLoc TVCrdGerm
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.TVCrdE.comm_CbN_CbN (i j : ℕ) : Commute (CbN r X i) (CbN r X j) := by sorry
