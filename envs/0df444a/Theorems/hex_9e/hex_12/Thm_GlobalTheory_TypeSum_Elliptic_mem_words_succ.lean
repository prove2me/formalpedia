-- Prove2me | Theorems.hex_9e.hex_12.Thm_GlobalTheory_TypeSum_Elliptic_mem_words_succ
-- name    : GlobalTheory.TypeSum.Elliptic.mem_words_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:07.243478+00:00
-- url     : https://prove2.me/theorems/9e12b141-7d8e-524d-8ae2-a4f7a9fe998c
-- title:
--   Elliptic: mem words succ
-- statement:
--   The Elliptic construction uses the mem words succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EllipticEstimateWordLeOnePlusLaplacianPow.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EllipticEstimateWordLeOnePlusLaplacianPow.lean#L29-L31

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
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type} [Fintype ι]
variable {D : ι → Module.End ℂ V}

theorem GlobalTheory.TypeSum.Elliptic.mem_words_succ {m : ℕ} {T : Module.End ℂ V} :
    T ∈ words D (m + 1) ↔ T ∈ words D m ∨ ∃ i, ∃ T' ∈ words D m, D i * T' = T := by sorry
