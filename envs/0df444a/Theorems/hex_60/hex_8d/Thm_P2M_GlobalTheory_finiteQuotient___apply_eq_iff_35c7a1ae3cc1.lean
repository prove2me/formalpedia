-- Prove2me | Theorems.hex_60.hex_8d.Thm_P2M_GlobalTheory_finiteQuotient___apply_eq_iff_35c7a1ae3cc1
-- name    : P2M_GlobalTheory_finiteQuotient___apply_eq_iff_35c7a1ae3cc1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:25.317082+00:00
-- url     : https://prove2.me/theorems/608dae3b-664c-5e08-a1aa-1ff7011ccc23
-- title:
--   P2 M Global Theory finite Quotient   apply eq iff 35c7a1ae3cc1: P2 M Global Theory finite Quotient   apply eq iff 35c7a1ae3cc1
-- statement:
--   The P2 M Global Theory finite Quotient   apply eq iff 35c7a1ae3cc1 construction uses the P2 M Global Theory finite Quotient   apply eq iff 35c7a1ae3cc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L497-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L497-L497

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory
variable {G : Type v} [Group G] {X Y Z : Scheme.{u}}
open GlobalTheory.finiteQuotient
variable (ρ : G →* Aut X) [Finite G] [OrbitsInAffineOpens ρ]

theorem P2M_GlobalTheory_finiteQuotient___apply_eq_iff_35c7a1ae3cc1 (x y : X) : π ρ x = π ρ y ↔ ∃ g, (ρ g).hom x = y := by sorry

alias «GlobalTheory».«finiteQuotient».«π_apply_eq_iff» := P2M_GlobalTheory_finiteQuotient___apply_eq_iff_35c7a1ae3cc1
