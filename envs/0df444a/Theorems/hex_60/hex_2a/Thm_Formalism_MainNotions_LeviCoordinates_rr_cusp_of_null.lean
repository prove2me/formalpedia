-- Prove2me | Theorems.hex_60.hex_2a.Thm_Formalism_MainNotions_LeviCoordinates_rr_cusp_of_null
-- name    : Formalism.MainNotions.LeviCoordinates.rr_cusp_of_null
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:33:13.993171+00:00
-- url     : https://prove2.me/theorems/602a558a-407e-467b-9cb1-6a17c1c1c003
-- title:
--   Levi Coordinates: rr cusp of null
-- statement:
--   The Levi Coordinates construction uses the rr cusp of null property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ProjectionCountCuspOfTrivialIdempotent.lean#L69-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ProjectionCountCuspOfTrivialIdempotent.lean#L69-L83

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

theorem Formalism.MainNotions.LeviCoordinates.rr_cusp_of_null (X : CData) (hd : RegData X) (Fv : X.L2) (h0 : (Fv : X.I.GA → ℂ) =ᵐ[X.μ] 0) :
    X.I.IsCuspFn (X.I.muA X.μf) (X.I.ext Fv) := by sorry
