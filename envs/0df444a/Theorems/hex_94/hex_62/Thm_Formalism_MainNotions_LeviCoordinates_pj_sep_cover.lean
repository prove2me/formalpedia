-- Prove2me | Theorems.hex_94.hex_62.Thm_Formalism_MainNotions_LeviCoordinates_pj_sep_cover
-- name    : Formalism.MainNotions.LeviCoordinates.pj_sep_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:21:37.031386+00:00
-- url     : https://prove2.me/theorems/946249db-a949-5684-a435-4b96ac585bc2
-- title:
--   Levi Coordinates: pj sep cover
-- statement:
--   The Levi Coordinates construction uses the pj sep cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LeftTranslateSet.lean#L19-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LeftTranslateSet.lean#L19-L47

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_1d.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LeftTranslateSet
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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

theorem Formalism.MainNotions.LeviCoordinates.pj_sep_cover (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [SFinite μ] (W : Set G)
    (hW : IsOpen W) (h1 : (1 : G) ∈ W) :
    ∃ S : Set G, S.Countable ∧ ∀ y : G, ∃ x ∈ S, ∃ a ∈ W, ∃ b ∈ W, y * a = x * b := by sorry
