-- Prove2me | Theorems.hex_d0.hex_9b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_biSet_disjoint
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_biSet_disjoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:34:01.050829+00:00
-- url     : https://prove2.me/theorems/d09b6077-d89b-5ed5-8f8c-0f9f2ed0c3b5
-- title:
--   Standard Monomial Space: proj bi Set disjoint
-- statement:
--   The Standard Monomial Space construction uses the proj bi Set disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2244-L2248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2244-L2248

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
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_biSet_disjoint {N r K : ℕ} {b' b'' c' c'' : Fin N → ℕ} (h : ¬ (b' = c' ∧ b'' = c'')) :
    Disjoint (biSet (r := r) (K := K) c' c'') (biSet (r := r) (K := K) b' b'') := by sorry
