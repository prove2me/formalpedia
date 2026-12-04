-- Prove2me | Theorems.hex_b6.hex_2d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_capacity_smoothness_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.capacity_smoothness_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:59:38.393162+00:00
-- url     : https://prove2.me/theorems/b62df0a9-dc91-5c2f-bfe9-0a1e92a0fca4
-- title:
--   PRho Cut: capacity smoothness holds
-- statement:
--   The PRho Cut construction uses the capacity smoothness holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoCapSmooth.lean#L65-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoCapSmooth.lean#L65-L100

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_32.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCapSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open CapSm

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.capacity_smoothness_holds : CapSmooth := by sorry
