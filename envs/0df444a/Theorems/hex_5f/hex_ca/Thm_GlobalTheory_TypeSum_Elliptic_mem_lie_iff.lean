-- Prove2me | Theorems.hex_5f.hex_ca.Thm_GlobalTheory_TypeSum_Elliptic_mem_lie_iff
-- name    : GlobalTheory.TypeSum.Elliptic.mem_lie_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:30:08.51968+00:00
-- url     : https://prove2.me/theorems/5fcab471-729d-53c3-b0b9-a44f6d8c0f74
-- title:
--   Elliptic: mem lie iff
-- statement:
--   The Elliptic construction uses the mem lie iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EllipticEstimateWordLeOnePlusLaplacianPow.lean#L204-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EllipticEstimateWordLeOnePlusLaplacianPow.lean#L204-L208

import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermitianJmBracket
import Definitions.hex_58.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EllipticEstimateWordLeOnePlusLaplacianPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.Elliptic
variable {n : ℕ}

theorem GlobalTheory.TypeSum.Elliptic.mem_lie_iff {ε : Fin n → Bool} {X : Mx n} : X ∈ lieSet ε ↔
    ∀ a b, star (X b a) * (if ε b then 1 else -1) + (if ε a then 1 else -1) * X a b = 0 := by sorry
