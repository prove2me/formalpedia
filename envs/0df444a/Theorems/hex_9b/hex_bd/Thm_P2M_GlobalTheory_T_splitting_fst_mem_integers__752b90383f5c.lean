-- Prove2me | Theorems.hex_9b.hex_bd.Thm_P2M_GlobalTheory_T_splitting_fst_mem_integers__752b90383f5c
-- name    : P2M_GlobalTheory_T_splitting_fst_mem_integers__752b90383f5c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:22:56.740637+00:00
-- url     : https://prove2.me/theorems/9bbd7527-04fa-4f6e-a8d6-5bb6d7e1f3f1
-- title:
--   P2 M Global Theory T splitting fst mem integers  752b90383f5c: P2 M Global Theory T splitting fst mem integers  752b90383f5c
-- statement:
--   The P2 M Global Theory T splitting fst mem integers  752b90383f5c construction uses the P2 M Global Theory T splitting fst mem integers  752b90383f5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplittingFstMemIntegersStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplittingFstMemIntegersStatement.lean#L9-L13

import Mathlib
import Definitions.hex_91.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplittingFstMemIntegers
import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_0a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplittingFstMemIntegersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_splitting_fst_mem_integers__752b90383f5c : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (spl : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F),
    (∀ a : v.adicCompletion F, spl ((1 : E) ⊗ₜ[F] a) = (a, a)) →
    ∀ z ∈ Formalism.BasicNotions.intV E v, (spl z).1 ∈ v.adicCompletionIntegers F := by sorry

alias «GlobalTheory».«T».«splitting_fst_mem_integers'» := P2M_GlobalTheory_T_splitting_fst_mem_integers__752b90383f5c
