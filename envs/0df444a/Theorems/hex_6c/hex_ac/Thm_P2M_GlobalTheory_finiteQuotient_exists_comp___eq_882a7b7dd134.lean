-- Prove2me | Theorems.hex_6c.hex_ac.Thm_P2M_GlobalTheory_finiteQuotient_exists_comp___eq_882a7b7dd134
-- name    : P2M_GlobalTheory_finiteQuotient_exists_comp___eq_882a7b7dd134
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:19:57.74139+00:00
-- url     : https://prove2.me/theorems/6cace85d-6cad-5a5d-bc0e-1698f99aca3c
-- title:
--   P2 M Global Theory finite Quotient exists comp   eq 882a7b7dd134: P2 M Global Theory finite Quotient exists comp   eq 882a7b7dd134
-- statement:
--   The P2 M Global Theory finite Quotient exists comp   eq 882a7b7dd134 construction uses the P2 M Global Theory finite Quotient exists comp   eq 882a7b7dd134 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L528-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L528-L529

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

theorem P2M_GlobalTheory_finiteQuotient_exists_comp___eq_882a7b7dd134 {k : Type u} [Field k] [IsAlgClosed k]
    (y : Spec (.of k) ⟶ finiteQuotient ρ) : ∃ x : Spec (.of k) ⟶ X, x ≫ π ρ = y := by sorry

alias «GlobalTheory».«finiteQuotient».«exists_comp_π_eq» := P2M_GlobalTheory_finiteQuotient_exists_comp___eq_882a7b7dd134
