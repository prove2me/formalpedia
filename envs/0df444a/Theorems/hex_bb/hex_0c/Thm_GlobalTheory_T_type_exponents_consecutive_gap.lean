-- Prove2me | Theorems.hex_bb.hex_0c.Thm_GlobalTheory_T_type_exponents_consecutive_gap
-- name    : GlobalTheory.T.type_exponents_consecutive_gap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:07:54.661926+00:00
-- url     : https://prove2.me/theorems/bb0c6cf0-e00d-5b1f-a0f5-1db9907bba74
-- title:
--   T: type exponents consecutive gap
-- statement:
--   The T construction uses the type exponents consecutive gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/TypeExponentsConsecutiveGapStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/TypeExponentsConsecutiveGapStatement.lean#L8-L9

import Mathlib
import Definitions.hex_33.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TypeExponentsConsecutiveGap
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_4e.hex_ea.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TypeExponentsConsecutiveGapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.type_exponents_consecutive_gap : ∀ (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)) (π : B.Mat k r → (Wq →L[ℂ] Wq)) (u : ℕ → ℝ), inWb k r z → 0 < Tz k r z → IsType k r z π u → (∀ i ∈ Finset.Ico 1 k, u (i + 1) + 1 ≤ u i) → ∀ i ∈ Finset.Icc 1 (k - 1), ∃ N : ℕ, u i - u (i + 1) = (N : ℝ) + 1 := by sorry
