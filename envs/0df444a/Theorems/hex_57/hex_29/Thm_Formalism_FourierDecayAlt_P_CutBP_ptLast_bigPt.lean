-- Prove2me | Theorems.hex_57.hex_29.Thm_Formalism_FourierDecayAlt_P_CutBP_ptLast_bigPt
-- name    : Formalism.FourierDecayAlt.P.CutBP.ptLast_bigPt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:42.47239+00:00
-- url     : https://prove2.me/theorems/5729b7de-cba3-596d-ac5b-024f788fd09c
-- title:
--   Cut BP: pt Last big Pt
-- statement:
--   The Cut BP construction uses the pt Last big Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLemB.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLemB.lean#L54-L63

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_41.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactCoefficientAppend
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ENNReal
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.ptLast_bigPt (r : ℕ) (c : Fin (r + 1) → ℂ) : D.ptLast (TBB.bigPt r c) = (1, c (Fin.last r)) := by sorry
