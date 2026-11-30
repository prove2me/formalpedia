-- Prove2me | Theorems.hex_8b.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_FlagSlope_val_det_le_one
-- name    : GlobalTheory.CompanionTheory.Ar.FlagSlope.val_det_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:15:29.078132+00:00
-- url     : https://prove2.me/theorems/8be103e3-28ee-5412-a8c5-4b8dc8efb0e7
-- title:
--   Flag Slope: val det le one
-- statement:
--   The Flag Slope construction uses the val det le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IntegralFlagEmbeddingCriterion.lean#L14-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IntegralFlagEmbeddingCriterion.lean#L14-L100

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_e9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagSlope
open Matrix InnerProductSpace

theorem GlobalTheory.CompanionTheory.Ar.FlagSlope.val_det_le_one {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) : ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) K),
    (∀ (i : Fin m) (c : Fin m → K), (∀ j, v (c j) ≤ 1) →
      (∀ k < i, ∑ j, c j * B k j = 0) → v (∑ j, c j * B i j) ≤ 1) →
    v B.det ≤ 1 := by sorry
