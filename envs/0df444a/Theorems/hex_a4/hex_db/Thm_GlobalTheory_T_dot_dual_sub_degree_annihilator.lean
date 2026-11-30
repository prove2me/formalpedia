-- Prove2me | Theorems.hex_a4.hex_db.Thm_GlobalTheory_T_dot_dual_sub_degree_annihilator
-- name    : GlobalTheory.T.dot_dual_sub_degree_annihilator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:42:05.218666+00:00
-- url     : https://prove2.me/theorems/a4db143b-af57-5fb4-af97-bbff2bfeaf65
-- title:
--   T: dot dual sub degree annihilator
-- statement:
--   The T construction uses the dot dual sub degree annihilator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DotDualSubDegreeAnnihilatorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DotDualSubDegreeAnnihilatorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DotDualSubDegreeAnnihilator
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_57.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DotDualSubDegreeAnnihilatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dot_dual_sub_degree_annihilator : ∀ (K : Type) [Field K] (C : ACurve K) (d : ℕ) (L : C.I → AddSubgroup (Fin d → K)) (W X : Submodule K (Fin d → K)), IsBun C L → (∀ u, u ∈ W ↔ ∀ φ ∈ X, u ⬝ᵥ φ = 0) → subDeg C (dotDual C L) X = deg C (dotDual C L) + subDeg C L W := by sorry
