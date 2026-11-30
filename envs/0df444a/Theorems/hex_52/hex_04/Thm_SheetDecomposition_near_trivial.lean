-- Prove2me | Theorems.hex_52.hex_04.Thm_SheetDecomposition_near_trivial
-- name    : SheetDecomposition.near_trivial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:28.801851+00:00
-- url     : https://prove2.me/theorems/52044979-4f0e-51b8-8c10-4ac94d390a10
-- title:
--   Sheet Decomposition: near trivial
-- statement:
--   The Sheet Decomposition construction uses the near trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInjA.lean#L171-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInjA.lean#L171-L207

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem SheetDecomposition.near_trivial {X : Type} [TopologicalSpace X] (R : X → RiemLat E g Λ) (hP : ∀ v, Continuous fun x => (R x).P v)
    (hH : Continuous fun x => (R x).Hm) (x₀ : X) (M : ℕ) (hM : 3 ≤ M) :
    ∀ᶠ p : X × X in 𝓝 (x₀, x₀), ∀ γ : Λ ≃ₗ[𝓞 E] Λ, (∀ v, ∃ e, γ v = v + M • e) →
      (∀ u v, reForm (R p.2) (γ u) (γ v) = reForm (R p.1) u v) → γ = 1 := by sorry
