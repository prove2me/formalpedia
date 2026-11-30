-- Prove2me | Theorems.hex_c3.hex_d4.Thm_GlobalTheory_VolArith_lVal_le
-- name    : GlobalTheory.VolArith.lVal_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:22:13.778193+00:00
-- url     : https://prove2.me/theorems/c3d4de0d-89bf-5611-b13c-9cd0e3595082
-- title:
--   Vol Arith: l Val le
-- statement:
--   The Vol Arith construction uses the l Val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsoluteHermitianVolumeBoundArith.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsoluteHermitianVolumeBoundArith.lean#L36-L48

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_b0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZetaProdSphereVolumeBounds
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_c6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsoluteHermitianVolumeBoundArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.VolArith

theorem GlobalTheory.VolArith.lVal_le (E : Type) [Field E] [NumberField E] [StarRing E] (hE : Formalism.HermitianLatticesTheory.IsCMUnram E)
    (M : ℕ) (hM : 3 ≤ M) :
    0 < Formalism.HermitianLatticesTheory.lValEta E M ∧
      Formalism.HermitianLatticesTheory.lValEta E M ≤ (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ M) ^ Formalism.HermitianLatticesTheory.fDeg E := by sorry
