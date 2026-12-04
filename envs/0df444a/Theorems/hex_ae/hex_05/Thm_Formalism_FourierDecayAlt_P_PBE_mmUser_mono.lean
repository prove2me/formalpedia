-- Prove2me | Theorems.hex_ae.hex_05.Thm_Formalism_FourierDecayAlt_P_PBE_mmUser_mono
-- name    : Formalism.FourierDecayAlt.P.PBE.mmUser_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:26:09.17654+00:00
-- url     : https://prove2.me/theorems/ae059c02-5bcc-5bf7-89ad-277e59d0a2fe
-- title:
--   PBE: mm User mono
-- statement:
--   The PBE construction uses the mm User mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormLevLimit.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FormLevLimit.lean#L134-L136

import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit
import Theorems.hex_26.hex_ef.Thm_Formalism_FourierDecayAlt_P_JCx2_mmUser_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.JCTx6.Lev0
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.PBE.mmUser_mono (P0 : M.Par) {L N : ℕ} (h : L ≤ N) : P5.mmUser P0 L ≤ P5.mmUser P0 N := by sorry
