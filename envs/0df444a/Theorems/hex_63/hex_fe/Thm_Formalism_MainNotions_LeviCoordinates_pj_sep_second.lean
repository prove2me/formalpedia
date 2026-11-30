-- Prove2me | Theorems.hex_63.hex_fe.Thm_Formalism_MainNotions_LeviCoordinates_pj_sep_second
-- name    : Formalism.MainNotions.LeviCoordinates.pj_sep_second
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:21:42.165777+00:00
-- url     : https://prove2.me/theorems/63fe8a78-6249-51e5-a6cc-2fea7481d38a
-- title:
--   Levi Coordinates: pj sep second
-- statement:
--   The Levi Coordinates construction uses the pj sep second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LeftTranslateSet.lean#L64-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LeftTranslateSet.lean#L64-L98

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_1d.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LeftTranslateSet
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
open MeasureTheory TopologicalSpace
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem Formalism.MainNotions.LeviCoordinates.pj_sep_second (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [SFinite μ] (U : ℕ → Set G)
    (hUo : ∀ n, IsOpen (U n)) (hU1 : ∀ n, (1 : G) ∈ U n) (hUb : ∀ V ∈ nhds (1 : G), ∃ n, U n ⊆ V) :
    SecondCountableTopology G := by sorry
