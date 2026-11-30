-- Prove2me | Theorems.hex_b0.hex_3c.Thm_Formalism_FourierDecayAlt_P5_update_mem_OmX
-- name    : Formalism.FourierDecayAlt.P5.update_mem_OmX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T02:53:49.181197+00:00
-- url     : https://prove2.me/theorems/b03c60e0-b613-5a61-bb58-a0ffad542dd9
-- title:
--   P5: update mem Om X
-- statement:
--   The P5 construction uses the update mem Om X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EqOfContinuousOffZero.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EqOfContinuousOffZero.lean#L55-L61

import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_c7.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqOfContinuousOffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T

theorem Formalism.FourierDecayAlt.P5.update_mem_OmX {m : ℕ} {c : Fin m → ℂ} (hc : c ∈ OmX m) (l : Fin m) {t : ℂ} (ht : t ≠ 0) :
    Function.update c l t ∈ OmX m := by sorry
