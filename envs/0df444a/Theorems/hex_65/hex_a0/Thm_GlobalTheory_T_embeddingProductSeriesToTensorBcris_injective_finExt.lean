-- Prove2me | Theorems.hex_65.hex_a0.Thm_GlobalTheory_T_embeddingProductSeriesToTensorBcris_injective_finExt
-- name    : GlobalTheory.T.embeddingProductSeriesToTensorBcris_injective_finExt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:54.205481+00:00
-- url     : https://prove2.me/theorems/65a044c4-04d4-5cc3-bb8c-633585e5a626
-- title:
--   T: embedding Product Series To Tensor Bcris injective fin Ext
-- statement:
--   The T construction uses the embedding Product Series To Tensor Bcris injective fin Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EmbeddingProductSeriesToTensorBcrisInjectiveFinEStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EmbeddingProductSeriesToTensorBcrisInjectiveFinEStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingProductSeriesToTensorBcrisInjectiveFinE
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_ac.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingProductSeriesToTensorBcrisInjectiveFinEStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.embeddingProductSeriesToTensorBcris_injective_finExt : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (LL : FinExt l) (t : Wq l a →ₐ[ℤ_[l]] ↥(OL LL)) (ϖ : PiSys l e), Function.Injective (ϖ.iB t ↥LL.1) := by sorry
