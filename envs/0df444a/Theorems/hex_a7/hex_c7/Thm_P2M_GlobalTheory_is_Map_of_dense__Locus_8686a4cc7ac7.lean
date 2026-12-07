-- Prove2me | Theorems.hex_a7.hex_c7.Thm_P2M_GlobalTheory_is_Map_of_dense__Locus_8686a4cc7ac7
-- name    : P2M_GlobalTheory_is_Map_of_dense__Locus_8686a4cc7ac7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:21:18.218079+00:00
-- url     : https://prove2.me/theorems/a7c7be5e-b2aa-5e63-95ce-a583a6bece1a
-- title:
--   P2 M Global Theory is Map of dense  Locus 8686a4cc7ac7: P2 M Global Theory is Map of dense  Locus 8686a4cc7ac7
-- statement:
--   The P2 M Global Theory is Map of dense  Locus 8686a4cc7ac7 construction uses the P2 M Global Theory is Map of dense  Locus 8686a4cc7ac7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDeltaRingHomOfDenseDeltaCommuteLocus.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDeltaRingHomOfDenseDeltaCommuteLocus.lean#L10-L35

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaAddSubMemPowStatement
import Definitions.hex_0f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomOfDenseDeltaCommuteLocus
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
open GlobalTheory

theorem P2M_GlobalTheory_is_Map_of_dense__Locus_8686a4cc7ac7 : ∀ (l : ℕ) [Fact l.Prime] (Q : Type) [CommRing Q] (C : Type) [CommRing C] (D : Delta l Q) (DC : Delta l C) (J : Ideal Q) (JC : Ideal C) (h : Q →+* C), (l : Q) ∈ J → J.map h ≤ JC → IsHausdorff JC C → (∀ (x : Q) (n : ℕ), ∃ a ∈ δLocus D DC h, x - a ∈ J ^ n) → IsδMap D DC h := by sorry

alias «GlobalTheory».«isδMap_of_dense_δLocus» := P2M_GlobalTheory_is_Map_of_dense__Locus_8686a4cc7ac7
