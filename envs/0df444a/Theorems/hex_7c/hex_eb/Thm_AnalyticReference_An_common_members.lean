-- Prove2me | Theorems.hex_7c.hex_eb.Thm_AnalyticReference_An_common_members
-- name    : AnalyticReference.An.common_members
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:16:05.93532+00:00
-- url     : https://prove2.me/theorems/7ceb2428-be77-5d21-af81-e9f85586b22b
-- title:
--   An: common members
-- statement:
--   The An construction uses the common members property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/CommonMembers.lean#L175-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/CommonMembers.lean#L175-L188

import Definitions.hex_4a.hex_6d.Def_Development_WeilBound_CoreStatements_CentralCharts_SmoothOnOfTame
import Definitions.hex_26.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelAnalyticDataExists
import Definitions.hex_0a.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothContinuous
import Definitions.hex_b3.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularPotentialLogGrowthPshStatement
import Definitions.hex_0e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedAtlasSmoothPotentialLocalStatement
import Definitions.hex_34.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedAtlasSncSectionStatement
import Definitions.hex_e7.hex_ed.Def_Development_WeilBound_CoreStatements_CentralCharts_CommonMembers
import Theorems.hex_4a.hex_a7.Thm_GlobalTheory_Published_GoodChernNumbers_line
import Theorems.hex_13.hex_de.Thm_GlobalTheory_ZH_TorsCrd_cen
import Theorems.hex_a1.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Semi_nb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.PB
variable {n : ℕ} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)}

theorem AnalyticReference.An.common_members {σ : Type} [Finite σ] {R : AnLogRes P ⊤ n} {L : LocPot R.X} {s : R.X → R.X → ℂ} {nb : ℕ}
    {m : Fin nb → ℕ} {W : Fin nb → Set R.X} (hL : IsPotential R.A L) (hs : IsSection R.A L s)
    (snc : IsSNC R.A L s m W) (hn : ∀ y, logNormSec L s y ≤ 0) {d : σ → K → ℤ} {u : σ → R.X → ℝ} {cen : σ → Prop}
    {ph : σ → R.X → ℝ} {phT : σ → ℝ → R.X → ℝ} {line : σ → ℝ → HermLine J}
    (h : ∀ a, ∃ C₅ C t₀, IsMember R L s (d a) (u a) (cen a) (ph a) (phT a) (line a) C₅ C t₀) :
    ∃ C₅ C t₀, ∀ a, IsMember R L s (d a) (u a) (cen a) (ph a) (phT a) (line a) C₅ C t₀ := by sorry
