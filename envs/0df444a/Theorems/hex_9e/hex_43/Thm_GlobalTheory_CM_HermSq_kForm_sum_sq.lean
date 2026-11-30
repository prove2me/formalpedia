-- Prove2me | Theorems.hex_9e.hex_43.Thm_GlobalTheory_CM_HermSq_kForm_sum_sq
-- name    : GlobalTheory.CM.HermSq.kForm_sum_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:36:06.216197+00:00
-- url     : https://prove2.me/theorems/9e43816f-bdc3-55db-9f6f-909a3c13e9f6
-- title:
--   Herm Sq: k Form sum sq
-- statement:
--   The Herm Sq construction uses the k Form sum sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MultipleOfHermitianFormSumOfNorms.lean#L150-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MultipleOfHermitianFormSumOfNorms.lean#L150-L171

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultipleOfHermitianFormSumOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.HermSq

theorem GlobalTheory.CM.HermSq.kForm_sum_sq : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H), IsKForm D ε h → (∀ x : D.La, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) → ∃ (N m : ℕ) (l : D.La →ₗ[OK H] (Fin m → OK H)) (r : (Fin m → OK H) →ₗ[OK H] D.La), 1 ≤ N ∧ r ∘ₗ l = LinearMap.id ∧ ∀ x y, (N : 𝓞 E) * (h x y : OK H) = ∑ k, ((l x k : OK H) : 𝓞 E) * H.bar (l y k : OK H) := by sorry
