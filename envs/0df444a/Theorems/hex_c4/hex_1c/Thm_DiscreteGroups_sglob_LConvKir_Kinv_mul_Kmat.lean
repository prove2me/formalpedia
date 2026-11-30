-- Prove2me | Theorems.hex_c4.hex_1c.Thm_DiscreteGroups_sglob_LConvKir_Kinv_mul_Kmat
-- name    : DiscreteGroups.sglob.LConvKir.Kinv_mul_Kmat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:06:34.595598+00:00
-- url     : https://prove2.me/theorems/c41c4738-f3ff-5ec3-9532-1dd0bf2b6f6f
-- title:
--   LConv Kir: Kinv mul Kmat
-- statement:
--   The LConv Kir construction uses the Kinv mul Kmat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/KmatMulKinv.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/KmatMulKinv.lean#L53-L55

import Mathlib
import Definitions.hex_6c.hex_9f.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirB
import Definitions.hex_ab.hex_c6.Def_Development_DiscreteGroups_GlobalIrreducibility_KmatMulKinv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands ValuativeRel Filter Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] {m : ℕ}

theorem DiscreteGroups.sglob.LConvKir.Kinv_mul_Kmat (jj : Fin (m + 1)) (a : Fin (m + 1) → k) (ha : a jj ≠ 0) :
    Kinv jj a * Kmat jj a = 1 := by sorry
