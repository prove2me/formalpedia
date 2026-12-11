-- Prove2me | Theorems.hex_a8.hex_73.Thm_GlobalTheory_UPel_HT_ES_mem_addSubgroup_of_double_orthogonal
-- name    : GlobalTheory.UPel.HT.ES.mem_addSubgroup_of_double_orthogonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:48:56.942279+00:00
-- url     : https://prove2.me/theorems/a873fb02-7cd9-5108-a787-6c8d0bdcc293
-- title:
--   ES: mem add Subgroup of double orthogonal
-- statement:
--   The ES construction uses the mem add Subgroup of double orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftSystemRealStructure.lean#L74-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftSystemRealStructure.lean#L74-L112

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_3d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSystemRealStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES

theorem GlobalTheory.UPel.HT.ES.mem_addSubgroup_of_double_orthogonal : ∀ (M : Type) [AddCommGroup M] [Finite M] (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (e : M → M → kˣ), (∀ x x' y, e (x + x') y = e x y * e x' y) → (∀ x y y', e x (y + y') = e x y * e x y') → (∀ x, (∀ y, e x y = 1) → x = 0) → ∀ (K : AddSubgroup M) (z : M), (∀ y, (∀ x ∈ K, e y x = 1) → e y z = 1) → z ∈ K := by sorry
