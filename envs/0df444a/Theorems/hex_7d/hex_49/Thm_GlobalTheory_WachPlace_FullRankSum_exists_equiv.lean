-- Prove2me | Theorems.hex_7d.hex_49.Thm_GlobalTheory_WachPlace_FullRankSum_exists_equiv
-- name    : GlobalTheory.WachPlace.FullRankSum.exists_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:59:23.556327+00:00
-- url     : https://prove2.me/theorems/7d49722a-b7ee-5aa8-8ce1-ebed8d5b5fe7
-- title:
--   Full Rank Sum: exists equiv
-- statement:
--   The Full Rank Sum construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatGoodOfBlockExtensionTwist.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatGoodOfBlockExtensionTwist.lean#L27-L35

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAdd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ff.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraFurther
import Definitions.hex_06.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatGoodOfBlockExtensionTwist
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv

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
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachPlace GlobalTheory.WachPlace.FullRankSum

theorem GlobalTheory.WachPlace.FullRankSum.exists_equiv {L : Type} [Field L] {n : ℕ} (B : Mx L n (n + 1)) (C : Mx L 1 (n + 1))
    (h : ∀ v, B.mulVec v = 0 → C.mulVec v = 0 → v = 0) :
    ∃ e : (Fin (n + 1) → L) ≃ₗ[L] (Fin n → L) × (Fin 1 → L), ∀ v, e v = (B.mulVec v, C.mulVec v) := by sorry
