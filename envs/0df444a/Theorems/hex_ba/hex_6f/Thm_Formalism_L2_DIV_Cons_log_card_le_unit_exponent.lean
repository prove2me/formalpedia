-- Prove2me | Theorems.hex_ba.hex_6f.Thm_Formalism_L2_DIV_Cons_log_card_le_unit_exponent
-- name    : Formalism.L2.DIV.Cons.log_card_le_unit_exponent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:34:58.842851+00:00
-- url     : https://prove2.me/theorems/ba6fd24d-fef5-5c4d-af82-d8900a734c33
-- title:
--   Cons: log card le unit exponent
-- statement:
--   The Cons construction uses the log card le unit exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBDGam.lean#L13-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBDGam.lean#L13-L57

import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_81.hex_d1.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBDGam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}

theorem Formalism.L2.DIV.Cons.log_card_le_unit_exponent {G : Type} [Fintype G] (L : SizeData₂ D) (hSG : SizeG L) (hSC : SizeCond L) (Del h0 : ℕ) (Nc : ℝ)
    (hNc : 0 ≤ Nc) (hc : Fintype.card G = D.what₂.restRowsFiniteGroupCard) :
    Real.log (Fintype.card G : ℝ) ≤ 2 * (ofRecord D L Del h0).unitE Nc := by sorry
