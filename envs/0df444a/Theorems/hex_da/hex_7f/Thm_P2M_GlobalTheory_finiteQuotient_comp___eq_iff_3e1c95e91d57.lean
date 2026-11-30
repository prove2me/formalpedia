-- Prove2me | Theorems.hex_da.hex_7f.Thm_P2M_GlobalTheory_finiteQuotient_comp___eq_iff_3e1c95e91d57
-- name    : P2M_GlobalTheory_finiteQuotient_comp___eq_iff_3e1c95e91d57
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:31.095003+00:00
-- url     : https://prove2.me/theorems/da7fb1e4-9f50-5501-b671-d35cb61bb1e0
-- title:
--   P2 M Global Theory finite Quotient comp   eq iff 3e1c95e91d57: P2 M Global Theory finite Quotient comp   eq iff 3e1c95e91d57
-- statement:
--   The P2 M Global Theory finite Quotient comp   eq iff 3e1c95e91d57 construction uses the P2 M Global Theory finite Quotient comp   eq iff 3e1c95e91d57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L525-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L525-L526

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

theorem P2M_GlobalTheory_finiteQuotient_comp___eq_iff_3e1c95e91d57 {k : Type u} [Field k] (x y : Spec (.of k) ⟶ X) :
    x ≫ π ρ = y ≫ π ρ ↔ ∃ g, x ≫ (ρ g).hom = y := by sorry

alias «GlobalTheory».«finiteQuotient».«comp_π_eq_iff» := P2M_GlobalTheory_finiteQuotient_comp___eq_iff_3e1c95e91d57
