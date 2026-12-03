-- Prove2me | Theorems.hex_52.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefTower_rootHt_affine
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.RefTower.rootHt_affine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:19:23.471953+00:00
-- url     : https://prove2.me/theorems/526d923d-1845-5fad-92ab-62ec84e164d9
-- title:
--   Ref Tower: root Ht affine
-- statement:
--   The Ref Tower construction uses the root Ht affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfReference.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfReference.lean#L52-L57

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_e4.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBoundStatement
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_12.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVarietyStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_8f.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantWeightGapShiftStatement
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefTower
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Ht.RefTower.rootHt_affine (R : RootModel Ψ N) (mu : Wt Ψ N) (s : ℝ) (L : Type) [Field L] [NumberField L]
    (w : (Σ k, R.ι k) → L) : rootHt R 1 mu s L w = rootHt R 1 mu 0 L w + s * rootHt R 1 0 1 L w := by sorry
