-- Prove2me | Theorems.hex_7b.hex_cd.Thm_Formalism_MainNotions_DIV_Inh_cT_eq
-- name    : Formalism.MainNotions.DIV.Inh.cT_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:52:03.989348+00:00
-- url     : https://prove2.me/theorems/7bcd48f5-1fdc-4818-9d9c-45f8f6a86156
-- title:
--   Inh: c T eq
-- statement:
--   The Inh construction uses the c T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L70-L70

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

theorem Formalism.MainNotions.DIV.Inh.cT_eq (M : Mat p q) : Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := by sorry
