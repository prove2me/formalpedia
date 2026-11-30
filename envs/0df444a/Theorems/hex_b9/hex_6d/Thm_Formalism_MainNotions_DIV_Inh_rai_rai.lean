-- Prove2me | Theorems.hex_b9.hex_6d.Thm_Formalism_MainNotions_DIV_Inh_rai_rai
-- name    : Formalism.MainNotions.DIV.Inh.rai_rai
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:03:55.568989+00:00
-- url     : https://prove2.me/theorems/b96dc9b4-d7b9-4a91-905f-7c011c606643
-- title:
--   Inh: rai rai
-- statement:
--   The Inh construction uses the rai rai property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L414-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L414-L428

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

theorem Formalism.MainNotions.DIV.Inh.rai_rai (l l' : Ln p q r s) : raiB l * raiB l' = raiB l' * raiB l := by sorry
