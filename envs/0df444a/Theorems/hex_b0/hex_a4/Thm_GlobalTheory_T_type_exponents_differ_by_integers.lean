-- Prove2me | Theorems.hex_b0.hex_a4.Thm_GlobalTheory_T_type_exponents_differ_by_integers
-- name    : GlobalTheory.T.type_exponents_differ_by_integers
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:00:57.429225+00:00
-- url     : https://prove2.me/theorems/b0a4acf9-19e9-5825-ba1e-7527c7a9e38b
-- title:
--   T: type exponents differ by integers
-- statement:
--   The T construction uses the type exponents differ by integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/TypeExponentsDifferByIntegersStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/TypeExponentsDifferByIntegersStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6b.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TypeExponentsDifferByIntegers
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_da.hex_db.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TypeExponentsDifferByIntegersStatement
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

theorem GlobalTheory.T.type_exponents_differ_by_integers : ∀ (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)) (π : B.Mat k r → (Wq →L[ℂ] Wq)) (u : ℕ → ℝ), inWb k r z → 0 < Tz k r z → IsType k r z π u → ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k, ∃ N : ℤ, u i - u j = (N : ℝ) := by sorry
