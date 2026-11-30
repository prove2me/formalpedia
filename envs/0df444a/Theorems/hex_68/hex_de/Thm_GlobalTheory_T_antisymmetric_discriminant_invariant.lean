-- Prove2me | Theorems.hex_68.hex_de.Thm_GlobalTheory_T_antisymmetric_discriminant_invariant
-- name    : GlobalTheory.T.antisymmetric_discriminant_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:31:23.411611+00:00
-- url     : https://prove2.me/theorems/68de85ea-2ada-4d11-8da3-c3e66ca1334d
-- title:
--   T: antisymmetric discriminant invariant
-- statement:
--   The T construction uses the antisymmetric discriminant invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariantStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariantStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_7d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.antisymmetric_discriminant_invariant : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (al be : ι → ℝ), AntiL j (delPol ι N * invForm j al be) ∧ (delPol ι N * invForm (N := N) j al be).IsHomogeneous (dimFl ι N + 1) := by sorry
