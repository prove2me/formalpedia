-- Prove2me | Theorems.hex_b5.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutHL_hpart2_SS
-- name    : Formalism.FourierDecayAlt.P.CutHL.hpart2_SS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:15:03.912078+00:00
-- url     : https://prove2.me/theorems/b5a40cb8-4f88-57f4-ae1c-f496b7145092
-- title:
--   Cut HL: hpart2 SS
-- statement:
--   The Cut HL construction uses the hpart2 SS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L228-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L228-L238

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.CutHL.hpart2_SS (hj : j + 1 ≤ r) :
    hpart2 (Hpk k r) (Matrix.single (esI k r ⟨j, by omega⟩) (esI k r ⟨j, by omega⟩) (1 : ℂ)) =
      hM k r j hj (Fin.last j) (Fin.last j) (-Complex.I / 2) := by sorry
