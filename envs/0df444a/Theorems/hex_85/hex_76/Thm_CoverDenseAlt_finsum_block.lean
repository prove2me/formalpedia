-- Prove2me | Theorems.hex_85.hex_76.Thm_CoverDenseAlt_finsum_block
-- name    : CoverDenseAlt.finsum_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:52:55.656589+00:00
-- url     : https://prove2.me/theorems/8576bf4e-2ecc-5fe8-934c-049e2a51eef3
-- title:
--   Cover Dense Alt: finsum block
-- statement:
--   The Cover Dense Alt construction uses the finsum block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/LineHtInvariantBaseChangeScaling.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/LineHtInvariantBaseChangeScaling.lean#L10-L31

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_5a.hex_43.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_LineHtInvariantBaseChangeScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt

theorem CoverDenseAlt.finsum_block {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {J : Type} [Fintype J] (x : J → L) (hx : x ≠ 0) (c : L') (hc : c ≠ 0) :
    ∑ᶠ v : FinitePlace L', Real.log (⨆ i, v (c * algebraMap L L' (x i))) =
      -(∑ σ : L' →+* ℂ, Real.log ‖σ c‖) +
        Module.finrank L L' * ∑ᶠ v : FinitePlace L, Real.log (⨆ i, v (x i)) := by sorry
