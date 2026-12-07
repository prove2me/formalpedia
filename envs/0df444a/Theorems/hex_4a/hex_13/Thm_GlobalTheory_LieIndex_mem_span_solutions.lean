-- Prove2me | Theorems.hex_4a.hex_13.Thm_GlobalTheory_LieIndex_mem_span_solutions
-- name    : GlobalTheory.LieIndex.mem_span_solutions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:06:42.252594+00:00
-- url     : https://prove2.me/theorems/4a13967f-d707-57de-8f4d-997f2371d857
-- title:
--   Lie Index: mem span solutions
-- statement:
--   The Lie Index construction uses the mem span solutions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L235-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L235-L303

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex

theorem GlobalTheory.LieIndex.mem_span_solutions {K C O : Type} [Field K] [NumberField K] [Field C] [CommRing O] [Algebra O C]
    (hO : Function.Injective (algebraMap O C)) {i : K →+* C} {j : 𝓞 K →+* O} (hj : ∀ a, algebraMap O C (j a) = i a)
    {n : ℕ} (Λ : Submodule (𝓞 K) (Fin n → K)) {ι : Type} (A : ι → Matrix (Fin n) (Fin n) K) {w : Fin n → C}
    (hw : w ∈ Submodule.span O ((fun c => i ∘ c) '' (Λ : Set (Fin n → K)))) (hA : ∀ α, ((A α).map i).mulVec w = 0) :
    w ∈ Submodule.span O ((fun c => i ∘ c) '' {c | c ∈ Λ ∧ ∀ α, (A α).mulVec c = 0}) := by sorry
