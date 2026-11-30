-- Prove2me | Theorems.hex_8c.hex_0b.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_comm_apply
-- name    : DiscreteGroups.sglob.LConv.IrreduciblePresentation.comm_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:28:10.358912+00:00
-- url     : https://prove2.me/theorems/8c0bbfee-33e8-50c9-adc2-30ef2fe3bb7a
-- title:
--   Irreducible Presentation: comm apply
-- statement:
--   The Irreducible Presentation construction uses the comm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrComm.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrComm.lean#L10-L13

import Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
import Definitions.hex_84.hex_f5.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open UniformSpace
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.IrreduciblePresentation

theorem DiscreteGroups.sglob.LConv.IrreduciblePresentation.comm_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S T : E →L[ℂ] E}
    (h : S * T = T * S) (v : E) : S (T v) = T (S v) := by sorry
