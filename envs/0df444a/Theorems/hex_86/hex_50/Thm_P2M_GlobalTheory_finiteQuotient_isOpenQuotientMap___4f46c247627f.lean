-- Prove2me | Theorems.hex_86.hex_50.Thm_P2M_GlobalTheory_finiteQuotient_isOpenQuotientMap___4f46c247627f
-- name    : P2M_GlobalTheory_finiteQuotient_isOpenQuotientMap___4f46c247627f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:19:53.591733+00:00
-- url     : https://prove2.me/theorems/8650c5c9-4120-54ef-b189-f0b615e94107
-- title:
--   P2 M Global Theory finite Quotient is Open Quotient Map   4f46c247627f: P2 M Global Theory finite Quotient is Open Quotient Map   4f46c247627f
-- statement:
--   The P2 M Global Theory finite Quotient is Open Quotient Map   4f46c247627f construction uses the P2 M Global Theory finite Quotient is Open Quotient Map   4f46c247627f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L499-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/ExistsIsAffineOpenOfFiniteOpensProj.lean#L499-L499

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

theorem P2M_GlobalTheory_finiteQuotient_isOpenQuotientMap___4f46c247627f : IsOpenQuotientMap (π ρ) := by sorry

alias «GlobalTheory».«finiteQuotient».«isOpenQuotientMap_π» := P2M_GlobalTheory_finiteQuotient_isOpenQuotientMap___4f46c247627f
