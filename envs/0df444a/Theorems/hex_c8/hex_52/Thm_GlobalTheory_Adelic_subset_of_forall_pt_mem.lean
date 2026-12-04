-- Prove2me | Theorems.hex_c8.hex_52.Thm_GlobalTheory_Adelic_subset_of_forall_pt_mem
-- name    : GlobalTheory.Adelic.subset_of_forall_pt_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:59:09.978796+00:00
-- url     : https://prove2.me/theorems/c8527d22-ba61-5b31-99c2-ac8c58c3eece
-- title:
--   Adelic: subset of forall pt mem
-- statement:
--   The Adelic construction uses the subset of forall pt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsetOfForallPtMem.lean#L11-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsetOfForallPtMem.lean#L11-L43

import Mathlib
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_28.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsetOfForallPtMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Adelic

theorem GlobalTheory.Adelic.subset_of_forall_pt_mem : ∀ (k : Type) [Field k] (S : LinSys k), S.IsVariety → ∀ (Ω : Type) [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] (Z : Set S.Y), IsClosed Z → ∀ U : Set S.Y, IsOpen U →
    (∀ x : S.Pt Ω, ptOf x.1 ∈ Z → ptOf x.1 ∈ U) → Z ⊆ U := by sorry
