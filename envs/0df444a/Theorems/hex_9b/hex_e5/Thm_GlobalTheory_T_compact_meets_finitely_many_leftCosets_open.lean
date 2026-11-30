-- Prove2me | Theorems.hex_9b.hex_e5.Thm_GlobalTheory_T_compact_meets_finitely_many_leftCosets_open
-- name    : GlobalTheory.T.compact_meets_finitely_many_leftCosets_open
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:15:41.960977+00:00
-- url     : https://prove2.me/theorems/9be5215e-5472-5334-84ce-f03c0eeef049
-- title:
--   T: compact meets finitely many left Cosets open
-- statement:
--   The T construction uses the compact meets finitely many left Cosets open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CompactMeetsFinitelyManyLeftCosetsOpenStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CompactMeetsFinitelyManyLeftCosetsOpenStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompactMeetsFinitelyManyLeftCosetsOpen
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_af.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompactMeetsFinitelyManyLeftCosetsOpenStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_meets_finitely_many_leftCosets_open : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G) (K : Set G), IsOpen (U : Set G) → IsCompact K → ∃ T : Finset G, ∀ k ∈ K, ∃ t ∈ T, ∃ u ∈ U, k = t * u := by sorry
