-- Prove2me | Theorems.hex_d2.hex_a9.Thm_Formalism_FourierDecayAlt_P_PBQ_nL_castM
-- name    : Formalism.FourierDecayAlt.P.PBQ.nL_castM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:42:16.125785+00:00
-- url     : https://prove2.me/theorems/d2a950fa-a8de-5e3f-b339-4463d35705fc
-- title:
--   PBQ: n L cast M
-- statement:
--   The PBQ construction uses the n L cast M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean#L179-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean#L179-L187

import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_c2.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UwClosedSubgroup
import Definitions.hex_8b.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesOnPbT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBQ.nL_castM {r j : ℕ} (hj : j + 1 ≤ r) (a : Fin j → ℂ) :
    LevelPointCoordinates.nL k r j hj a = D.castM (by omega : j + (r - j) = r) (U.Rn k j (r - j) (cL a, 0)) := by sorry
