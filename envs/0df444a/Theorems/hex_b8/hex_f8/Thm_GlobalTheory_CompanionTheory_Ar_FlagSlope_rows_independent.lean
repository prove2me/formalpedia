-- Prove2me | Theorems.hex_b8.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_FlagSlope_rows_independent
-- name    : GlobalTheory.CompanionTheory.Ar.FlagSlope.rows_independent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:15:29.67979+00:00
-- url     : https://prove2.me/theorems/b8f8c17b-4feb-5eb3-85f2-1e2d24516bad
-- title:
--   Flag Slope: rows independent
-- statement:
--   The Flag Slope construction uses the rows independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IntegralFlagEmbeddingCriterion.lean#L229-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IntegralFlagEmbeddingCriterion.lean#L229-L261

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

theorem GlobalTheory.CompanionTheory.Ar.FlagSlope.rows_independent {K : Type*} [Field K] (r m : ℕ) (J : Fin m → Fin r → K)
    (hjump : ∀ i : Fin m, ∃ (σ : K →+* ℂ) (c : Fin r → ℂ),
      (∀ k < i, ∑ j, c j * σ (J k j) = 0) ∧ ∑ j, c j * σ (J i j) ≠ 0)
    (w : Fin m → K) (hw : ∀ j, ∑ i, J i j * w i = 0) : w = 0 := by sorry
