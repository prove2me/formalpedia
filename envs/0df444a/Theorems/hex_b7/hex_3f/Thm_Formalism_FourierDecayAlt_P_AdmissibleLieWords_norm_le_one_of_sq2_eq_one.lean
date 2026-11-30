-- Prove2me | Theorems.hex_b7.hex_3f.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_norm_le_one_of_sq2_eq_one
-- name    : Formalism.FourierDecayAlt.P.AdmissibleLieWords.norm_le_one_of_sq2_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T16:24:32.060539+00:00
-- url     : https://prove2.me/theorems/b73fb226-9153-4f01-9f7c-07bb8136f8d1
-- title:
--   Admissible Lie Words: norm le one of sq2 eq one
-- statement:
--   The Admissible Lie Words construction uses the norm le one of sq2 eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Sq2UnitOfEqOneOfSq2EqDiv.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Sq2UnitOfEqOneOfSq2EqDiv.lean#L44-L52

import Definitions.hex_79.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleOfUnitWords
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Definitions.hex_db.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Sq2UnitOfEqOneOfSq2EqDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexConjugate ContDiff Manifold Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.AdmissibleLieWords
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.AdmissibleLieWords.norm_le_one_of_sq2_eq_one {m : ℕ} {v : Fin m → ℂ} (h : C6.sq2 v = 1) : ‖v‖ ≤ 1 := by sorry
