-- Prove2me | Theorems.hex_a0.hex_e9.Thm_UpperTheory_exists_mem_KO_eq_stdFrame_mul_of_isPrimFrame_fin
-- name    : UpperTheory.exists_mem_KO_eq_stdFrame_mul_of_isPrimFrame_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:46:23.950257+00:00
-- url     : https://prove2.me/theorems/a0e91930-33a5-53ae-b2f0-fbb32ae81455
-- title:
--   Upper Theory: exists mem KO eq std Frame mul of is Prim Frame fin
-- statement:
--   The Upper Theory construction uses the exists mem KO eq std Frame mul of is Prim Frame fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsMemKOEqStdFrameMulOfIsPrimFrameFin.lean#L8-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsMemKOEqStdFrameMulOfIsPrimFrameFin.lean#L8-L80

import Mathlib
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
import Definitions.hex_94.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGLMulIsPrimitiveFrameDiagonalLattice
import Definitions.hex_37.hex_64.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMemKOEqStdFrameMulOfIsPrimFrameFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil ValuativeRel
open Matrix

theorem UpperTheory.exists_mem_KO_eq_stdFrame_mul_of_isPrimFrame_fin :
    ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] {a' : ℕ} (σ : A ⊕ Fin a' ≃ D) (X : Matrix A D k), IsPrimFrame (GlobalTheory.SplitFlip.stdLat k D) X → ∃ κ ∈ GlobalTheory.SplitWeil.KO k D, X = X0 k σ * (invT κ).val := by sorry
