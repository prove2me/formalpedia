-- Prove2me | Theorems.hex_9e.hex_b7.Thm_GlobalTheory_AdaptUnitary_exists_unitary_adapted
-- name    : GlobalTheory.AdaptUnitary.exists_unitary_adapted
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:43:25.461872+00:00
-- url     : https://prove2.me/theorems/9eb768e7-42c4-5039-a6a7-19ca25ab672a
-- title:
--   Adapt Unitary: exists unitary adapted
-- statement:
--   The Adapt Unitary construction uses the exists unitary adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsUnitaryOfSelfDual.lean#L134-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsUnitaryOfSelfDual.lean#L134-L161

import Mathlib
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUnitaryOfSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdaptUnitary
open NumberField IsDedekindDomain
open scoped Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj

theorem GlobalTheory.AdaptUnitary.exists_unitary_adapted : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (n : ℕ)
    (Λ : GenLat E n) (N : ℕ), Λ.Unimod → 0 < N → Ideal.span {(N : 𝓞 E)} • stdLat E n ≤ Λ.La → ∀ m : ℕ, 0 < m →
    ∃ (k : ℕ) (ga : Matrix (Fin n) (Fin n) E), Nat.Coprime k m ∧
      (∀ i j, ∑ b, IsCMField.complexConj E (ga b i) * ga b j = if i = j then 1 else 0) ∧
      (∀ v ∈ Λ.La, (k : E) • ga.mulVec v ∈ stdLat E n) ∧
      ∀ v ∈ stdLat E n, ∃ w ∈ Λ.La, (k : E) • v = ga.mulVec w := by sorry
