-- Prove2me | Theorems.hex_67.hex_26.Thm_P2M_GlobalTheory_SeenSize_mulVec_apply__e01117c42e86
-- name    : P2M_GlobalTheory_SeenSize_mulVec_apply__e01117c42e86
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:18:36.903148+00:00
-- url     : https://prove2.me/theorems/6726288e-24b8-5180-9098-c5b5791628a0
-- title:
--   P2 M Global Theory Seen Size mul Vec apply  e01117c42e86: P2 M Global Theory Seen Size mul Vec apply  e01117c42e86
-- statement:
--   The P2 M Global Theory Seen Size mul Vec apply  e01117c42e86 construction uses the P2 M Global Theory Seen Size mul Vec apply  e01117c42e86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeAdelicVectorSizeProductMulUnitaryQuotientHeigh.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeAdelicVectorSizeProductMulUnitaryQuotientHeigh.lean#L39-L40

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePlaceRelativeNormLeLocalSizePowStatement
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceRelativeNormLeMaxEmbeddingPowStatement
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.SeenSize
variable {D : D7}

theorem P2M_GlobalTheory_SeenSize_mulVec_apply__e01117c42e86 {n : ℕ} (M : Matrix (Fin n) (Fin n) (AE D)) (x : Fin n → AE D) (i : Fin n) :
    (M *ᵥ x) i = ∑ j, M i j * x j := by sorry

alias «GlobalTheory».«SeenSize».«mulVec_apply'» := P2M_GlobalTheory_SeenSize_mulVec_apply__e01117c42e86
