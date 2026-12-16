-- Prove2me | Theorems.hex_77.hex_0d.Thm_GlobalTheory_MumMult_sum_attach_eq_sum_of_subset
-- name    : GlobalTheory.MumMult.sum_attach_eq_sum_of_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:17:38.461639+00:00
-- url     : https://prove2.me/theorems/770d29af-7324-5315-9c48-47817c7145d7
-- title:
--   Mum Mult: sum attach eq sum of subset
-- statement:
--   The Mum Mult construction uses the sum attach eq sum of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfSameExpansionThickeningOpen.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfSameExpansionThickeningOpen.lean#L20-L24

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartExpOn
import Definitions.hex_d8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSameExpansionThickeningOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.MumMult

theorem GlobalTheory.MumMult.sum_attach_eq_sum_of_subset {β M : Type*} [AddCommMonoid M] {S S' : Finset β} (hS : S ⊆ S') (F : β → M)
    (T : S → M) (hT : ∀ x, T x = F x) (hz : ∀ α ∈ S', α ∉ S → F α = 0) :
    ∑ x ∈ S.attach, T x = ∑ α ∈ S', F α := by sorry
