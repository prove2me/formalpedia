-- Prove2me | Theorems.hex_8c.hex_48.Thm_GlobalTheory_IndLineGL_continuous_relProj_midCol
-- name    : GlobalTheory.IndLineGL.continuous_relProj_midCol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:04.844512+00:00
-- url     : https://prove2.me/theorems/8c4894b0-8565-5772-a156-a8856d619c19
-- title:
--   Ind Line GL: continuous rel Proj mid Col
-- statement:
--   The Ind Line GL construction uses the continuous rel Proj mid Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L184-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L184-L186

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_a0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorDeterminantPairEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type} [Fintype ι] [LinearOrder ι] {m : ℕ}
  {c : Fin 3 → ι → Type} [∀ j i, Fintype (c j i)] [∀ j i, DecidableEq (c j i)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable (g : ∀ j, (Σ i, c j i) ≃ Fin (blk3 m j)) (ρ : Representation ℂ (∀ j, Levi k (c j)) X)

theorem GlobalTheory.IndLineGL.continuous_relProj_midCol : Continuous (relProj k g) := by sorry
