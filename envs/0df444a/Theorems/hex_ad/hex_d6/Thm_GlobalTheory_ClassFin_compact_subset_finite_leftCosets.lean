-- Prove2me | Theorems.hex_ad.hex_d6.Thm_GlobalTheory_ClassFin_compact_subset_finite_leftCosets
-- name    : GlobalTheory.ClassFin.compact_subset_finite_leftCosets
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:53.835313+00:00
-- url     : https://prove2.me/theorems/add6a527-bad1-4b00-b365-694549b035fb
-- title:
--   Class Fin: compact subset finite left Cosets
-- statement:
--   The Class Fin construction uses the compact subset finite left Cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CompactMeetsFinitelyManyLeftCosetsOpen.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CompactMeetsFinitelyManyLeftCosetsOpen.lean#L8-L17

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_0e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompactMeetsFinitelyManyLeftCosetsOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.compact_subset_finite_leftCosets (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : Subgroup G) (K : Set G) (hU : IsOpen (U : Set G))
    (hK : IsCompact K) : ∃ T : Finset G, ∀ k ∈ K, ∃ t ∈ T, ∃ u ∈ U, k = t * u := by sorry
