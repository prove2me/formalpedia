-- Prove2me | Theorems.hex_c8.hex_33.Thm_GlobalTheory_T_isAutStableSLMatrixGroup_image_blockDiagPart
-- name    : GlobalTheory.T.isAutStableSLMatrixGroup_image_blockDiagPart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:07:37.163156+00:00
-- url     : https://prove2.me/theorems/c833891e-0b3a-5c6a-b500-13dbe0694b4b
-- title:
--   T: is Aut Stable SLMatrix Group image block Diag Part
-- statement:
--   The T construction uses the is Aut Stable SLMatrix Group image block Diag Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsAutStableSLMatrixGroupImageBlockDiagPartStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsAutStableSLMatrixGroupImageBlockDiagPartStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAutStableSLMatrixGroupImageBlockDiagPart
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAutStableSLMatrixGroupImageBlockDiagPartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAutStableSLMatrixGroup_image_blockDiagPart : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ), IsPre Γ → e * e = e → (∀ g ∈ Γ, (1 - e.map (algebraMap ℚ ℂ)) * g * e.map (algebraMap ℚ ℂ) = 0) → IsPre (blk e '' Γ) := by sorry
