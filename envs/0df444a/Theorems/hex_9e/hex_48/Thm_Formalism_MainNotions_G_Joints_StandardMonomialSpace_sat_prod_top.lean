-- Prove2me | Theorems.hex_9e.hex_48.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sat_prod_top
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_prod_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:43:13.372242+00:00
-- url     : https://prove2.me/theorems/9e48ab2c-a42f-50b9-b3cc-65d12e607f3b
-- title:
--   Standard Monomial Space: sat prod top
-- statement:
--   The Standard Monomial Space construction uses the sat prod top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1530-L1559
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1530-L1559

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_prod_top (O : Type) [CommRing O] (N r K : ℕ) :
    Submodule.span O {G : MvPolynomial (Fin N × Fin (r + K)) O | ∃ (a : MvPolynomial (Fin N × Fin r) O)
      (b : MvPolynomial (Fin N × Fin K) O), G = rename (plVar (K := K)) a * rename (tanVar (r := r)) b} = ⊤ := by sorry
