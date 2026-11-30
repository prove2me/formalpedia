-- Prove2me | Theorems.hex_6c.hex_de.Thm_Formalism_MainNotions_LeviCoordinates_pj_sep_nbhd
-- name    : Formalism.MainNotions.LeviCoordinates.pj_sep_nbhd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:21:41.75963+00:00
-- url     : https://prove2.me/theorems/6cdee601-3542-50fe-8ab2-b77c5766b31f
-- title:
--   Levi Coordinates: pj sep nbhd
-- statement:
--   The Levi Coordinates construction uses the pj sep nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LeftTranslateSet.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LeftTranslateSet.lean#L49-L62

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

theorem Formalism.MainNotions.LeviCoordinates.pj_sep_nbhd (U : ℕ → Set G) (hUb : ∀ V ∈ nhds (1 : G), ∃ n, U n ⊆ V) (V : Set G) (hV : V ∈ nhds (1 : G)) :
    ∃ n, ∀ a ∈ U n, ∀ b ∈ U n, a * b⁻¹ ∈ V ∧ a⁻¹ * b ∈ V := by sorry
