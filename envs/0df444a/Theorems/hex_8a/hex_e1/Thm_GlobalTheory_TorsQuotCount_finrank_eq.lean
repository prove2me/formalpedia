-- Prove2me | Theorems.hex_8a.hex_e1.Thm_GlobalTheory_TorsQuotCount_finrank_eq
-- name    : GlobalTheory.TorsQuotCount.finrank_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:50.21711+00:00
-- url     : https://prove2.me/theorems/8ae1330d-c5b9-5875-9489-7a8fef61a3b2
-- title:
--   Tors Quot Count: finrank eq
-- statement:
--   The Tors Quot Count construction uses the finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardKilledByIdealModIntEqAbsNormPow.lean#L21-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardKilledByIdealModIntEqAbsNormPow.lean#L21-L53

import Mathlib
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardQuotPowSmulBoundsDvrFgModule
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardKilledByIdealModIntEqAbsNormPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NumberField
open GlobalTheory GlobalTheory.TorsQuotCount
variable {K : Type} [Field K] [NumberField K] {M : Type} [AddCommGroup M] [Module (𝓞 K) M]

theorem GlobalTheory.TorsQuotCount.finrank_eq [Module.Free ℤ M] [Module.Finite ℤ M] (r : ℕ)
    (hr : Module.finrank ℤ M = r * Module.finrank ℚ K) : Module.finrank (𝓞 K) M = r := by sorry
