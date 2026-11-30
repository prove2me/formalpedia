-- Prove2me | Theorems.hex_93.hex_1c.Thm_P2M_GlobalTheory_finiteQuotient_isFinite___903012bee172
-- name    : P2M_GlobalTheory_finiteQuotient_isFinite___903012bee172
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:19:57.54514+00:00
-- url     : https://prove2.me/theorems/931ccf5d-8d4e-521e-804c-b2c30f23a84c
-- title:
--   P2 M Global Theory finite Quotient is Finite   903012bee172: P2 M Global Theory finite Quotient is Finite   903012bee172
-- statement:
--   The P2 M Global Theory finite Quotient is Finite   903012bee172 construction uses the P2 M Global Theory finite Quotient is Finite   903012bee172 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L549-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L549-L551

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
variable {S S' : Scheme.{u}} (f : X ⟶ S) (hf : ∀ g, (ρ g).hom ≫ f = f)
include hf

theorem P2M_GlobalTheory_finiteQuotient_isFinite___903012bee172 [LocallyOfFiniteType f] : IsFinite (π ρ) := by sorry

alias «GlobalTheory».«finiteQuotient».«isFinite_π» := P2M_GlobalTheory_finiteQuotient_isFinite___903012bee172
