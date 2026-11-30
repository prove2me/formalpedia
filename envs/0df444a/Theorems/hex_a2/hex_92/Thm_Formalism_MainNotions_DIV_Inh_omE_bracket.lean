-- Prove2me | Theorems.hex_a2.hex_92.Thm_Formalism_MainNotions_DIV_Inh_omE_bracket
-- name    : Formalism.MainNotions.DIV.Inh.omE_bracket
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:43.108586+00:00
-- url     : https://prove2.me/theorems/a292c1e6-40d5-53c2-aa43-431dd2f128b6
-- title:
--   Inh: om E bracket
-- statement:
--   The Inh construction uses the om E bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L430-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L430-L467

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
open MvPolynomial
variable {p q r s : ℕ}

theorem Formalism.MainNotions.DIV.Inh.omE_bracket (l l' m m' : Ln p q r s) :
    omE l l' * omE m m' - omE m m' * omE l l' =
      (if l' = m then omE l m' else 0) - (if m' = l then omE m l' else 0) := by sorry
