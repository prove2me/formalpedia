-- Prove2me | Theorems.hex_84.hex_1f.Thm_GlobalTheory_EllipticZero_exists_four
-- name    : GlobalTheory.EllipticZero.exists_four
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:11:26.245244+00:00
-- url     : https://prove2.me/theorems/841f422f-01da-4aa9-a0a7-bbe56c1b9620
-- title:
--   Elliptic Zero: exists four
-- statement:
--   The Elliptic Zero construction uses the exists four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EllipticPointsStabilizer.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EllipticPointsStabilizer.lean#L36-L40

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_e5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JInvariantEqualSl2OrbitStatement
import Definitions.hex_61.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EllipticPointsStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.EllipticZero

theorem GlobalTheory.EllipticZero.exists_four : ∃ (σ : ℍ) (u : SL(2, ℤ)), u • σ = σ ∧
    IsPrimitiveRoot (denom (u : GL (Fin 2) ℝ) σ) 4 := by sorry
