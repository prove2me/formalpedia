-- Prove2me | Theorems.hex_ba.hex_2c.Thm_PositivityTheory_EqVol_mem_hat_iff
-- name    : PositivityTheory.EqVol.mem_hat_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:21:41.066548+00:00
-- url     : https://prove2.me/theorems/ba2c01e4-795d-5edf-b8f9-70e195995f82
-- title:
--   Eq Vol: mem hat iff
-- statement:
--   The Eq Vol construction uses the mem hat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/LocalToAdelic.lean#L15-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/LocalToAdelic.lean#L15-L64

import Definitions.hex_5b.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_Assembly
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
import Definitions.hex_b4.hex_39.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CptLact
import Definitions.hex_6d.hex_07.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LocalToAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
open IsDedekindDomain
open scoped TensorProduct

theorem PositivityTheory.EqVol.mem_hat_iff {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Λ : Submodule (𝓞 E) (Fin r → E)}
    (hΛ : IsLat Λ) (y : Fin r → Adf (maximalRealSubfield E) E) :
    y ∈ hatLat (maximalRealSubfield E) Λ.toAddSubgroup ↔
      ∀ v, (fun i => GroundTheory.Heights₂.Heights.StrongApprox.compAt E v (y i)) ∈ GlobalTheory.SelfDualGenus.locLattice v Λ := by sorry
