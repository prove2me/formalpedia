-- Prove2me | Theorems.hex_65.hex_98.Thm_Formalism_MainNotions_LeviCoordinates_pj_sep_T_open
-- name    : Formalism.MainNotions.LeviCoordinates.pj_sep_T_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:52:09.424204+00:00
-- url     : https://prove2.me/theorems/6598b902-0ae6-5255-806e-0f91da9957e2
-- title:
--   Levi Coordinates: pj sep T open
-- statement:
--   The Levi Coordinates construction uses the pj sep T open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LeftTranslateSet.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LeftTranslateSet.lean#L16-L17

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

theorem Formalism.MainNotions.LeviCoordinates.pj_sep_T_open {W : Set G} (hW : IsOpen W) (x : G) : IsOpen (leftTranslateSet W x) := by sorry
