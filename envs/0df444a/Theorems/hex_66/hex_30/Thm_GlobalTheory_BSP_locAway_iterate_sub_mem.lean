-- Prove2me | Theorems.hex_66.hex_30.Thm_GlobalTheory_BSP_locAway_iterate_sub_mem
-- name    : GlobalTheory.BSP.locAway_iterate_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:25:00.970868+00:00
-- url     : https://prove2.me/theorems/6630c213-85da-5e8f-965e-b1400f5ea5f9
-- title:
--   BSP: loc Away iterate sub mem
-- statement:
--   The BSP construction uses the loc Away iterate sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyCompletedLocalizationPrism.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyCompletedLocalizationPrism.lean#L28-L38

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_13.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicCompletionRegularAndTorsionBoundedStatement
import Definitions.hex_6f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeltaRingStructureAdicCompletionStatement
import Definitions.hex_60.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomOfDenseDeltaCommuteLocusStatement
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsAdicCompletionMapOfFgStatement
import Definitions.hex_58.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingHomExtendIsAdicCompletionMapStatement
import Definitions.hex_36.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomEqOfIsAdicCompletionMapStatement
import Definitions.hex_71.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeltaRingStructureLocalizationStatement
import Definitions.hex_b5.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismLocalizationSpanNonZeroDivisorBoundedTorsioStatement
import Definitions.hex_ce.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyCompletedLocalizationPrism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.locAway_iterate_sub_mem {l : ℕ} {A : Type} [CommRing A] (D : Delta l A) (f : A) (m : ℕ) :
    D.φ^[m] f - f ^ (l ^ m) ∈ Ideal.span {(l : A)} := by sorry
