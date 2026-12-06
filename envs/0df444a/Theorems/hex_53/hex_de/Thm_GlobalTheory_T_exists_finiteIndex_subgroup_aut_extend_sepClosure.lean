-- Prove2me | Theorems.hex_53.hex_de.Thm_GlobalTheory_T_exists_finiteIndex_subgroup_aut_extend_sepClosure
-- name    : GlobalTheory.T.exists_finiteIndex_subgroup_aut_extend_sepClosure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:38:16.027511+00:00
-- url     : https://prove2.me/theorems/53de2075-2894-53b2-bfe9-71795c26b9d7
-- title:
--   T: exists finite Index subgroup aut extend sep Closure
-- statement:
--   The T construction uses the exists finite Index subgroup aut extend sep Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteIndexSubgroupAutExtendSepClosureStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteIndexSubgroupAutExtendSepClosureStatement.lean#L10-L11

import Mathlib
import Definitions.hex_42.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteIndexSubgroupAutExtendSepClosure
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_1e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteIndexSubgroupAutExtendSepClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finiteIndex_subgroup_aut_extend_sepClosure : ∀ (K L Ω Ω' : Type) [Field K] [Field L] [Field Ω] [Field Ω'] [Algebra K L] [FiniteDimensional K L] [Algebra K Ω] [IsSepClosure K Ω] [Algebra L Ω'] [IsSepClosure L Ω'] [Algebra K Ω'] [IsScalarTower K L Ω'] (j : Ω →ₐ[K] Ω'), ∃ H : Subgroup (Ω ≃ₐ[K] Ω), H.FiniteIndex ∧ ∀ σ ∈ H, ∃ σ' : Ω' ≃ₐ[L] Ω', ∀ x, σ' (j x) = j (σ x) := by sorry
