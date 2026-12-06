-- Prove2me | Theorems.hex_a2.hex_4c.Thm_GlobalTheory_T_indefinite_unitary_lie_orthonormal_bases_props
-- name    : GlobalTheory.T.indefinite_unitary_lie_orthonormal_bases_props
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:35:00.513618+00:00
-- url     : https://prove2.me/theorems/a24c9a77-1e81-5789-9ab8-37d79b5b6dec
-- title:
--   T: indefinite unitary lie orthonormal bases props
-- statement:
--   The T construction uses the indefinite unitary lie orthonormal bases props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IndefiniteUnitaryLieOrthonormalBasesPropsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IndefiniteUnitaryLieOrthonormalBasesPropsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndefiniteUnitaryLieOrthonormalBasesProps
import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_1a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndefiniteUnitaryLieOrthonormalBasesPropsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.indefinite_unitary_lie_orthonormal_bases_props : ∀ (n : ℕ) (ε : Fin n → Bool), (∀ i, kB ε i ∈ lieSet ε ∧ (kB ε i)ᴴ = -kB ε i ∧ hs (kB ε i) ≤ 1) ∧ ∀ b, pB ε b ∈ lieSet ε ∧ (pB ε b)ᴴ = pB ε b := by sorry
