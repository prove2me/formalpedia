-- Prove2me | Theorems.hex_68.hex_5c.Thm_LevelTowerAlt_oFamily_image
-- name    : LevelTowerAlt.oFamily_image
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:16:39.378933+00:00
-- url     : https://prove2.me/theorems/685c5dba-1a34-5de1-afd6-d2fa3ecc5a05
-- title:
--   Level Tower Alt: o Family image
-- statement:
--   The Level Tower Alt construction uses the o Family image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPhiNormSq.lean#L198-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPhiNormSq.lean#L198-L248

import Mathlib
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodDecompositionNearBoundary
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_53.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpanStatement
import Definitions.hex_03.hex_3b.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPhiNormSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit

theorem LevelTowerAlt.oFamily_image {E : Type} [Field E] [NumberField E] {g r : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
    {W I : Submodule (𝓞 E) Λ} (per : W →+ (Fin g → ℂ)) (ρ : 𝓞 E →+* Module.End ℂ (Fin g → ℂ)) (hIW : I ≤ W)
    (hinj : Function.Injective per) (hact : ∀ (c : 𝓞 E) (x : W), per (c • x) = ρ c (per x))
    (y : Fin r → W) (hy : ∀ a, (y a : Λ) ∈ I) (hli : LinearIndependent (𝓞 E) y)
    (hidx : (Submodule.span (𝓞 E) (Set.range fun a => (y a : Λ))).toAddSubgroup.relIndex I.toAddSubgroup ≠ 0) :
    IsOFamily ρ (AddSubgroup.closure {p | ∃ x : W, (x : Λ) ∈ I ∧ p = per x}) fun a => per (y a) := by sorry
