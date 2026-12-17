-- Prove2me | Theorems.hex_7c.hex_2c.Thm_GlobalTheory_lt_of_notMem_ratSpan_of_mem_ratSpan
-- name    : GlobalTheory.lt_of_notMem_ratSpan_of_mem_ratSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:49:09.676968+00:00
-- url     : https://prove2.me/theorems/7c2c85d4-957c-59b1-850b-ab1ba9ae7ce6
-- title:
--   Global Theory: lt of not Mem rat Span of mem rat Span
-- statement:
--   The Global Theory construction uses the lt of not Mem rat Span of mem rat Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RankIncreaseOfNonSpan.lean#L10-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RankIncreaseOfNonSpan.lean#L10-L55

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_14.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankIncreaseOfNonSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory

theorem GlobalTheory.lt_of_notMem_ratSpan_of_mem_ratSpan (X : Type) [AddCommGroup X] (m m' : ℕ)
    (δ : Fin m → LinearMap.BilinForm ℤ X) (ε : Fin m' → LinearMap.BilinForm ℤ X)
    (w : LinearMap.BilinForm ℤ X) (hδ : LinearIndependent ℤ δ)
    (hw : ¬ ∃ (M : ℕ) (a : Fin m → ℤ), 0 < M ∧ (M : ℤ) • w = ∑ i, a i • δ i)
    (hδε : ∀ j, ∃ (k : ℕ) (c : Fin m' → ℤ), 0 < k ∧ (k : ℤ) • δ j = ∑ i, c i • ε i)
    (hwε : ∃ (k : ℕ) (c : Fin m' → ℤ), 0 < k ∧ (k : ℤ) • w = ∑ i, c i • ε i) : m < m' := by sorry
