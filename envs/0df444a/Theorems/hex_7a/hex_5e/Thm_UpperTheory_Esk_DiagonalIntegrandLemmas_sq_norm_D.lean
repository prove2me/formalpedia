-- Prove2me | Theorems.hex_7a.hex_5e.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_sq_norm_D
-- name    : UpperTheory.Esk.DiagonalIntegrandLemmas.sq_norm_D
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:06:03.234013+00:00
-- url     : https://prove2.me/theorems/7a5e8f16-9f90-4916-9da7-3459703676c4
-- title:
--   Diagonal Integrand Lemmas: sq norm D
-- statement:
--   The Diagonal Integrand Lemmas construction uses the sq norm D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalIntegrandVanishesProof.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalIntegrandVanishesProof.lean#L18-L19

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalIntegrandLemmas

theorem UpperTheory.Esk.DiagonalIntegrandLemmas.sq_norm_D (A s x : ℝ) : ‖D A s x‖ ^ 2 = A ^ 2 * x ^ 2 + s ^ 2 := by sorry
