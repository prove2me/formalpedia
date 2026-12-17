-- Prove2me | Theorems.hex_bc.hex_08.Thm_GlobalTheory_T_rank_increase_of_non_span
-- name    : GlobalTheory.T.rank_increase_of_non_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:17:31.972099+00:00
-- url     : https://prove2.me/theorems/bc085cb2-d1e4-5c83-95d3-f6d1bcc5af5a
-- title:
--   T: rank increase of non span
-- statement:
--   The T construction uses the rank increase of non span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RankIncreaseOfNonSpanStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RankIncreaseOfNonSpanStatement.lean#L10-L11

import Mathlib
import Definitions.hex_14.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankIncreaseOfNonSpan
import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankIncreaseOfNonSpanStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rank_increase_of_non_span : ∀ (X : Type) [AddCommGroup X] (m m' : ℕ) (δ : Fin m → LinearMap.BilinForm ℤ X) (ε : Fin m' → LinearMap.BilinForm ℤ X) (w : LinearMap.BilinForm ℤ X), LinearIndependent ℤ δ → (¬ ∃ (M : ℕ) (a : Fin m → ℤ), 0 < M ∧ (M : ℤ) • w = ∑ i, a i • δ i) → (∀ j, ∃ (k : ℕ) (c : Fin m' → ℤ), 0 < k ∧ (k : ℤ) • δ j = ∑ i, c i • ε i) → (∃ (k : ℕ) (c : Fin m' → ℤ), 0 < k ∧ (k : ℤ) • w = ∑ i, c i • ε i) → m < m' := by sorry
