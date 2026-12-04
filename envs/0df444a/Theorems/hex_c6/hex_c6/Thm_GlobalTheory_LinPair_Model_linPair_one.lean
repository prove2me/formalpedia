-- Prove2me | Theorems.hex_c6.hex_c6.Thm_GlobalTheory_LinPair_Model_linPair_one
-- name    : GlobalTheory.LinPair.Model.linPair_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:35.022635+00:00
-- url     : https://prove2.me/theorems/c6c65f55-16cb-50e5-9760-a2939ce6125c
-- title:
--   Model: lin Pair one
-- statement:
--   The Model construction uses the lin Pair one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L167-L172

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.Published.HoweDualityFiniteModel
open scoped Matrix
open GlobalTheory GlobalTheory.LinPair GlobalTheory.LinPair.Model
variable {k : Type} [Field k] [Invertible (2 : k)] {E : Type} [Field E] [Algebra k E] (c : E →ₐ[k] E)
variable [TopologicalSpace k] [IsTopologicalRing k] [LocallyCompactSpace k] [TopologicalSpace E] [IsModuleTopology k E]

theorem GlobalTheory.LinPair.Model.linPair_one (ψ : AddChar k ℂ) (ξ : E) (JA : Matrix (Fin 0) (Fin 0) E) {β ν : Type} [Fintype β] [DecidableEq β]
    [Fintype ν] [DecidableEq ν] (JB : Matrix β β E) (Cy : Matrix β ν E) (hL : IsLagr c JB Cy)
    (co : Darboux (symp c ξ JA JB) Empty) : IsLinPair c ψ ξ JA JB co 1 Cy 1 := by sorry
