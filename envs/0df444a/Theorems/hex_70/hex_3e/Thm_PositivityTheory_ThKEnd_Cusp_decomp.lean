-- Prove2me | Theorems.hex_70.hex_3e.Thm_PositivityTheory_ThKEnd_Cusp_decomp
-- name    : PositivityTheory.ThKEnd.Cusp.decomp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:05:52.163279+00:00
-- url     : https://prove2.me/theorems/703e7deb-d7c4-560c-b6a1-9af9caa6f8f6
-- title:
--   Cusp: decomp
-- statement:
--   The Cusp construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L38-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L38-L72

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem PositivityTheory.ThKEnd.Cusp.decomp (l : (V → ℂ) →ₗ[ℂ] ℂ) (L : AddSubgroup V) (s : Finset V) : ∀ φ : V → ℂ, (∀ x, ∀ v ∈ L, φ (x + v) = φ x) →
    (∀ y, φ y ≠ 0 → ∃ c ∈ s, y - c ∈ L) → (∀ x, φ x ≠ 0 → l (cosI L x) = 0) → l φ = 0 := by sorry
