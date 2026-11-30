-- Prove2me | Theorems.hex_71.hex_42.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sat_range
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:18.706247+00:00
-- url     : https://prove2.me/theorems/714295cf-eac5-50f7-b43b-63cb8ded9734
-- title:
--   Standard Monomial Space: sat range
-- statement:
--   The Standard Monomial Space construction uses the sat range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1489-L1502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1489-L1502

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_range {R σ τ : Type*} [CommRing R] [IsDomain R] (g : τ → σ) (hg : Function.Injective g)
    (f : MvPolynomial σ R) (a : R) (ha : a ≠ 0) (h : ∃ q, rename g q = a • f) : ∃ q, rename g q = f := by sorry
