-- Prove2me | Theorems.hex_80.hex_39.Thm_Formalism_MainNotions_flipTwoThree_natWeight_eq_lamCol_sub
-- name    : Formalism.MainNotions.flipTwoThree.natWeight_eq_lamCol_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:04:09.11178+00:00
-- url     : https://prove2.me/theorems/80397d6c-dba7-50c9-84f6-0396883f9bf1
-- title:
--   flip Two Three: nat Weight eq lam Col sub
-- statement:
--   The flip Two Three construction uses the nat Weight eq lam Col sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L78-L82

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.natWeight_eq_lamCol_sub (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (l : Fin (D.R.N 0)) :
    (((((D.fm u).lam 0 τ).natW l : ℕ)) : ℝ) = (lamCol D u τ l : ℝ) - (lamCol D u τ (D.R.k - 1) : ℝ) := by sorry
