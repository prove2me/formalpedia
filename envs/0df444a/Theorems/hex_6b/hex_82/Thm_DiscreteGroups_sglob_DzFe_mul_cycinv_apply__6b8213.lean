-- Prove2me | Theorems.hex_6b.hex_82.Thm_DiscreteGroups_sglob_DzFe_mul_cycinv_apply__6b8213
-- name    : DiscreteGroups.sglob.DzFe.mul_cycinv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:42.204797+00:00
-- url     : https://prove2.me/theorems/6b821347-c833-5524-8f2a-1145576a1d31
-- title:
--   Dz Fe: mul cycinv apply
-- statement:
--   The Dz Fe construction uses the mul cycinv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L47-L53

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}

theorem DiscreteGroups.sglob.DzFe.mul_cycinv_apply (Z : Mt g (m + 1)) (i k : Fin (m + 1)) :
    (Z * (((cyc g (m + 1))⁻¹ : Gn g (m + 1)) : Mt g (m + 1))) i k = Z i ((finRotate (m + 1)).symm k) := by sorry
