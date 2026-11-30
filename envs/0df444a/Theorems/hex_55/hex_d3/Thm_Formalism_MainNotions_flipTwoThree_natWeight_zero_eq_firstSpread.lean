-- Prove2me | Theorems.hex_55.hex_d3.Thm_Formalism_MainNotions_flipTwoThree_natWeight_zero_eq_firstSpread
-- name    : Formalism.MainNotions.flipTwoThree.natWeight_zero_eq_firstSpread
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:04:12.096702+00:00
-- url     : https://prove2.me/theorems/55d35496-16c1-5b91-80fd-6d3d8370f756
-- title:
--   flip Two Three: nat Weight zero eq first Spread
-- statement:
--   The flip Two Three construction uses the nat Weight zero eq first Spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L91-L94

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

theorem Formalism.MainNotions.flipTwoThree.natWeight_zero_eq_firstSpread (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    (((((D.fm u).lam 0 τ).natW ⟨0, rank_zero_pos D⟩ : ℕ)) : ℝ) = firstColumnSpread D u τ := by sorry
