-- Prove2me | Theorems.hex_9b.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_UWset_sub_Sset
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.UWset_sub_Sset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:45:48.781654+00:00
-- url     : https://prove2.me/theorems/9bda7bfe-ee9b-50a7-bc8c-30bf216ba5ad
-- title:
--   Jf S: UWset sub Sset
-- statement:
--   The Jf S construction uses the UWset sub Sset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSmoothCut.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSmoothCut.lean#L81-L82

import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_81.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSmoothCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.UWset_sub_Sset (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : UWset k r z ⊆ Sset k r z := by sorry
