-- Prove2me | Theorems.hex_68.hex_9e.Thm_DiscreteGroups_sglob_DzType_stdChar_shift_intCast
-- name    : DiscreteGroups.sglob.DzType.stdChar_shift_intCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:32:48.893727+00:00
-- url     : https://prove2.me/theorems/689ed08c-adc1-5a89-98a2-9a32b228e121
-- title:
--   Dz Type: std Char shift int Cast
-- statement:
--   The Dz Type construction uses the std Char shift int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsEqMulShiftToCircle.lean#L30-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsEqMulShiftToCircle.lean#L30-L51

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_fa.hex_7f.Def_GroundTheory_LocalFields_LocalFourierPadic
import Definitions.hex_4d.hex_0b.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsEqMulShiftToCircle
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.stdChar_shift_intCast (g : ℕ) [Fact g.Prime] (s : ZMod g) (x : ℤ_[g]) :
    GroundTheory.LocalField.Padic.stdChar g (((s.val : ℚ_[g]) / g) * (x : ℚ_[g])) =
      ZMod.toCircle (s * PadicInt.toZMod x) := by sorry
