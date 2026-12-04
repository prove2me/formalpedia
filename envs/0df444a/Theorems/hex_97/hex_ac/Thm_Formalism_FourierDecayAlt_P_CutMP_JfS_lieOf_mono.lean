-- Prove2me | Theorems.hex_97.hex_ac.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_lieOf_mono
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.lieOf_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:46:06.025483+00:00
-- url     : https://prove2.me/theorems/97acabb4-c394-5e63-92e0-1e77b5a4cea5
-- title:
--   Jf S: lie Of mono
-- statement:
--   The Jf S construction uses the lie Of mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSmoothCut.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSmoothCut.lean#L78-L79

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

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.lieOf_mono {k r : ℕ} {A B' : Set (B.Mat k r)} (h : A ⊆ B') : lieOf A ⊆ lieOf B' := by sorry
