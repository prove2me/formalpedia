-- Prove2me | Theorems.hex_82.hex_8c.Thm_ReciprocityTheory_PGsh_fw_add_single
-- name    : ReciprocityTheory.PGsh.fw_add_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T11:09:47.202507+00:00
-- url     : https://prove2.me/theorems/828caaa5-dbee-452f-8531-174cd1437171
-- title:
--   PGsh: fw add single
-- statement:
--   The PGsh construction uses the fw add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FischerSmulRight.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FischerSmulRight.lean#L45-L48

import Definitions.hex_d6.hex_8f.Def_ReciprocityTheory_DualLattices_FischerAdjointStatement
import Definitions.hex_e0.hex_04.Def_ReciprocityTheory_DualLattices_FischerSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open scoped Classical
open ReciprocityTheory ReciprocityTheory.PGsh
variable {ν : ℕ} {ι : Type*}

theorem ReciprocityTheory.PGsh.fw_add_single (B : Fin ν × ι →₀ ℕ) (v : Fin ν × ι) :
    fw (B + Finsupp.single v 1) = fw B * ((B v : ℂ) + 1) := by sorry
