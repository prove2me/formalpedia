-- Prove2me | Theorems.hex_9b.hex_c9.Thm_GlobalTheory_CuspFactor_irrPar_iff_cuspidalProduct
-- name    : GlobalTheory.CuspFactor.irrPar_iff_cuspidalProduct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:52:30.458736+00:00
-- url     : https://prove2.me/theorems/9bc9298a-b41c-5163-aa3c-ecb5ecdb36ec
-- title:
--   Cusp Factor: irr Par iff cuspidal Product
-- statement:
--   The Cusp Factor construction uses the irr Par iff cuspidal Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L347-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L347-L348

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

theorem GlobalTheory.CuspFactor.irrPar_iff_cuspidalProduct : BlockProductIsomorphism.IrrPar ↔ BlockEmbeddingFactors.CuspidalProduct := by sorry
