-- Prove2me | Theorems.hex_bd.hex_8c.Thm_Formalism_MainNotions_DIV_Inh_low_rai
-- name    : Formalism.MainNotions.DIV.Inh.low_rai
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:11:52.146231+00:00
-- url     : https://prove2.me/theorems/bd8c5aba-f7b0-51fd-b056-364612a487b6
-- title:
--   Inh: low rai
-- statement:
--   The Inh construction uses the low rai property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L380-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L380-L396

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

theorem Formalism.MainNotions.DIV.Inh.low_rai (l l' : Ln p q r s) : lowB l * raiB l' = raiB l' * lowB l + if l = l' then 1 else 0 := by sorry
