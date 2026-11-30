-- Prove2me | Theorems.hex_5b.hex_ed.Thm_GlobalTheory_EllipticZero_denom_mul_SL
-- name    : GlobalTheory.EllipticZero.denom_mul_SL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:11:22.803072+00:00
-- url     : https://prove2.me/theorems/5bed344b-8ac8-4adf-890f-67c0ed9411a0
-- title:
--   Elliptic Zero: denom mul SL
-- statement:
--   The Elliptic Zero construction uses the denom mul SL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EllipticPointsStabilizer.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EllipticPointsStabilizer.lean#L10-L16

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

theorem GlobalTheory.EllipticZero.denom_mul_SL (g h : SL(2, ℤ)) (z : ℍ) :
    denom ((g * h : SL(2, ℤ)) : GL (Fin 2) ℝ) z
      = denom (g : GL (Fin 2) ℝ) ((h • z : ℍ) : ℂ) * denom (h : GL (Fin 2) ℝ) z := by sorry
