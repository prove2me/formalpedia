-- Prove2me | Theorems.hex_a9.hex_8c.Thm_DiscreteGroups_sglob_LConv_cornerHom_apply
-- name    : DiscreteGroups.sglob.LConv.cornerHom_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:26:46.377158+00:00
-- url     : https://prove2.me/theorems/a98c2a58-f637-5d4d-8ced-b98ce696b86c
-- title:
--   LConv: corner Hom apply
-- statement:
--   The LConv construction uses the corner Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvBigB.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvBigB.lean#L14-L14

import Definitions.hex_e1.hex_ac.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigA
import Definitions.hex_a6.hex_7c.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] {m : ℕ}

theorem DiscreteGroups.sglob.LConv.cornerHom_apply (g : GL (Fin m) k) : cornerHom g = corner g := by sorry
