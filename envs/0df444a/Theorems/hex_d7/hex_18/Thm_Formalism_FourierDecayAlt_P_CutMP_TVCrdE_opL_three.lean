-- Prove2me | Theorems.hex_d7.hex_18.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_opL_three
-- name    : Formalism.FourierDecayAlt.P.CutMP.TVCrdE.opL_three
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:22:33.061622+00:00
-- url     : https://prove2.me/theorems/d7181d38-1931-55c8-83cf-df2a5949f171
-- title:
--   TVCrd E: op L three
-- statement:
--   The TVCrd E construction uses the op L three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCrd.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCrd.lean#L28-L28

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

theorem Formalism.FourierDecayAlt.P.CutMP.TVCrdE.opL_three (l : Fin r) : opL (E := X) l 3 = pbOp l := by sorry
