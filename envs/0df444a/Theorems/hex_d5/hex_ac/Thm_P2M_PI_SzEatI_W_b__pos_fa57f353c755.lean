-- Prove2me | Theorems.hex_d5.hex_ac.Thm_P2M_PI_SzEatI_W_b__pos_fa57f353c755
-- name    : P2M_PI_SzEatI_W_b__pos_fa57f353c755
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:42:30.822135+00:00
-- url     : https://prove2.me/theorems/d5accad1-a170-4c2c-9a41-8117f63e580c
-- title:
--   P2 M PI Sz Eat I W b  pos fa57f353c755: P2 M PI Sz Eat I W b  pos fa57f353c755
-- statement:
--   The P2 M PI Sz Eat I W b  pos fa57f353c755 construction uses the P2 M PI Sz Eat I W b  pos fa57f353c755 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/BDivXNonneg.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/BDivXNonneg.lean#L25-L25

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} (L : SizeData₂ D)

theorem P2M_PI_SzEatI_W_b__pos_fa57f353c755 : 0 < L.sc.b' := by sorry

alias «PI».«SzEatI».«W».«b'_pos» := P2M_PI_SzEatI_W_b__pos_fa57f353c755
