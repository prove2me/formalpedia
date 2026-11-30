-- Prove2me | Theorems.hex_5c.hex_93.Thm_GlobalTheory_LevelOneLocal_differentiableAt_comp
-- name    : GlobalTheory.LevelOneLocal.differentiableAt_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:02.193485+00:00
-- url     : https://prove2.me/theorems/5c935a84-51d8-50b1-80bd-ce0cc49bfb25
-- title:
--   Level One Local: differentiable At comp
-- statement:
--   The Level One Local construction uses the differentiable At comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelOneSimpleZeroFormAtPoint.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelOneSimpleZeroFormAtPoint.lean#L39-L41

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_a6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinWronskianNeZeroStatement
import Definitions.hex_e5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JInvariantEqualSl2OrbitStatement
import Definitions.hex_84.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EllipticPointsStabilizerStatement
import Definitions.hex_b6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOneSimpleZeroFormAtPoint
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
open GlobalTheory GlobalTheory.LevelOneLocal

theorem GlobalTheory.LevelOneLocal.differentiableAt_comp {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    DifferentiableAt ℂ (f ∘ ofComplex) τ := by sorry
