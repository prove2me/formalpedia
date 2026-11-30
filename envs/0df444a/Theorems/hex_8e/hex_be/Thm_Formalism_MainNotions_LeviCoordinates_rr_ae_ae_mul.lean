-- Prove2me | Theorems.hex_8e.hex_be.Thm_Formalism_MainNotions_LeviCoordinates_rr_ae_ae_mul
-- name    : Formalism.MainNotions.LeviCoordinates.rr_ae_ae_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:23:50.673878+00:00
-- url     : https://prove2.me/theorems/8ebe2aac-904e-5c13-977b-09c9b1e46e9c
-- title:
--   Levi Coordinates: rr ae ae mul
-- statement:
--   The Levi Coordinates construction uses the rr ae ae mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ProjectionCountCuspOfTrivialIdempotent.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ProjectionCountCuspOfTrivialIdempotent.lean#L11-L27

import Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
import Definitions.hex_8c.hex_36.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionCountCuspOfTrivialIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.rr_ae_ae_mul {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] (μ ν : Measure G) [SFinite μ] [SFinite ν]
    [μ.IsMulLeftInvariant] {Z : Set G} (hZ : μ Z = 0) : ∀ᵐ x ∂μ, ∀ᵐ m ∂ν, m * x ∉ Z := by sorry
