-- Prove2me | Theorems.hex_9d.hex_1d.Thm_GlobalTheory_CompanionTheory_FarSeries_summable_along
-- name    : GlobalTheory.CompanionTheory.FarSeries.summable_along
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:17:41.777629+00:00
-- url     : https://prove2.me/theorems/9d1d7e05-8244-5fe2-8bc4-41647bda3b7b
-- title:
--   Far Series: summable along
-- statement:
--   The Far Series construction uses the summable along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinFarEstimate.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinFarEstimate.lean#L35-L49

import Mathlib
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_8e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CosetSumAlongMulEquivSubgroups
import Definitions.hex_c2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFarEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FarSeries
open PositivityTheory.RgEis PositivityTheory.Rg.SwEis Topology

theorem GlobalTheory.CompanionTheory.FarSeries.summable_along {G G' : Type} [Group G] [Group G'] [TopologicalSpace G'] (Φ : G ≃* G') (Γ P : Subgroup G) (Γ' K' P' : Subgroup G')
    (hΓ : ∀ g, g ∈ Γ ↔ Φ g ∈ Γ') (hP : ∀ g, g ∈ P ↔ Φ g ∈ P') (η : G' → ℝ) (hη : IsHt Γ' K' P' η) (x : ℝ)
    (hc : Conv Γ' P' fun g => x * η g) : Summable fun q : Cos P Γ => Real.exp (x * η (Φ (rep q))) := by sorry
