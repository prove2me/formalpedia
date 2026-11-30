-- Prove2me | Theorems.hex_99.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Ht_RefLow_rootHt_mu_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.RefLow.rootHt_mu_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:27:16.609738+00:00
-- url     : https://prove2.me/theorems/993c17d8-51bd-5c92-9cb6-fb3e1ecb1df2
-- title:
--   Ref Low: root Ht mu zero
-- statement:
--   The Ref Low construction uses the root Ht mu zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RefLowerOfFibreInput.lean#L190-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RefLowerOfFibreInput.lean#L190-L193

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_1a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightBoundedUnitStatement
import Definitions.hex_c4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBoundsStatement
import Definitions.hex_79.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedFlagDegreeLowerBoundStatement
import Definitions.hex_f6.hex_40.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OrthogonalFlagDegreeComparisonStatement
import Definitions.hex_3b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalNormOutsideFiniteSet
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_f0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RefLowerOfFibreInput
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefLow
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Ht.RefLow.rootHt_mu_zero (R : RootModel Ψ N) (mu : Wt Ψ N) (L : Type) [Field L] [NumberField L]
    (w : (Σ k, R.ι k) → L) :
    rootHt R 1 mu 0 L w = -∑ τ, ∑ l, mu τ l * lineHt (R.x 1 (τ, l)) L w := by sorry
