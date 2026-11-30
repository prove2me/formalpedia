-- Prove2me | Theorems.hex_be.hex_9c.Thm_DiscreteGroups_sglob_LConvKir_Kmat_single
-- name    : DiscreteGroups.sglob.LConvKir.Kmat_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:09:55.236458+00:00
-- url     : https://prove2.me/theorems/be9cc027-aef6-518c-8cd9-4407e34e8afc
-- title:
--   LConv Kir: Kmat single
-- statement:
--   The LConv Kir construction uses the Kmat single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/KmatMulKinv.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/KmatMulKinv.lean#L57-L61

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

theorem DiscreteGroups.sglob.LConvKir.Kmat_single (jj : Fin (m + 1)) : Kmat jj (Pi.single jj (1 : k)) = 1 := by sorry
