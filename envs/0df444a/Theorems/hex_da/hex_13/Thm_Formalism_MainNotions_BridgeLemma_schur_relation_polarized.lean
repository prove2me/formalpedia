-- Prove2me | Theorems.hex_da.hex_13.Thm_Formalism_MainNotions_BridgeLemma_schur_relation_polarized
-- name    : Formalism.MainNotions.BridgeLemma.schur_relation_polarized
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:14:22.744147+00:00
-- url     : https://prove2.me/theorems/da13f325-4198-4cb1-981d-ea98b8069c64
-- title:
--   Bridge Lemma: schur relation polarized
-- statement:
--   The Bridge Lemma construction uses the schur relation polarized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L166-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L166-L208

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

theorem Formalism.MainNotions.BridgeLemma.schur_relation_polarized (σ : G →* (H →L[ℂ] H)) (hc : ∀ x, Continuous fun g => σ g x) (d : ℝ)
    (hS : SchurOrthogonalityRelation μ σ d) (x1 x2 y1 y2 : H) :
    ∫ g, ⟪y1, σ g x1⟫_ℂ * (starRingEnd ℂ) ⟪y2, σ g x2⟫_ℂ ∂μ = ⟪x2, x1⟫_ℂ * ⟪y1, y2⟫_ℂ / d := by sorry
