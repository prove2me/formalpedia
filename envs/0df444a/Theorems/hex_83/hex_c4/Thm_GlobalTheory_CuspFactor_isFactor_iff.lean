-- Prove2me | Theorems.hex_83.hex_c4.Thm_GlobalTheory_CuspFactor_isFactor_iff
-- name    : GlobalTheory.CuspFactor.isFactor_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:52:29.791128+00:00
-- url     : https://prove2.me/theorems/83c4d7f6-e44c-5fe9-828a-65577a42545f
-- title:
--   Cusp Factor: is Factor iff
-- statement:
--   The Cusp Factor construction uses the is Factor iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L238-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L238-L249

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {F : Type} [Field F] {r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {V' : Type} [AddCommGroup V'] [Module ℂ V']

theorem GlobalTheory.CuspFactor.isFactor_iff [Finite F] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) (c : ℕ) {d : ℕ}
    {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL (Fin d) F) W) :
    BlockProductIsomorphism.IsFactor b σ c ρ ↔ ∃ h, BlockEmbeddingFactors.HasFactor b σ c h ρ := by sorry
