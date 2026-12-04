-- Prove2me | Theorems.hex_6c.hex_52.Thm_GlobalTheory_FinSchemeRank_finrank_eq_card_sections_mul
-- name    : GlobalTheory.FinSchemeRank.finrank_eq_card_sections_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:44:03.372484+00:00
-- url     : https://prove2.me/theorems/6c5293c4-8b5b-543a-b11c-dc49d1d3666c
-- title:
--   Fin Scheme Rank: finrank eq card sections mul
-- statement:
--   The Fin Scheme Rank construction uses the finrank eq card sections mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiberEqCardSectionsMulLength.lean#L80-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiberEqCardSectionsMulLength.lean#L80-L145

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_b7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoSpecHomSpecMapAppTop
import Definitions.hex_a0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFiberEqCardSectionsMulLength
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinSchemeRank

theorem GlobalTheory.FinSchemeRank.finrank_eq_card_sections_mul : ∀ (k : Type) [Field k] [IsAlgClosed k] (P : Scheme.{0}) (q : P ⟶ Sp k),
    IsFinite q → ∀ (m : ℕ∞), (∀ x : P, Module.length (P.presheaf.stalk x) (P.presheaf.stalk x) = m) →
    ∀ z : Sp k, (q.finrank z : ℕ∞) = (Nat.card {s : Sp k ⟶ P // s ≫ q = 𝟙 _} : ℕ∞) * m := by sorry
