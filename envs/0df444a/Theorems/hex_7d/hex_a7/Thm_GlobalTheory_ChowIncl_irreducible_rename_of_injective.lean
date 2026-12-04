-- Prove2me | Theorems.hex_7d.hex_a7.Thm_GlobalTheory_ChowIncl_irreducible_rename_of_injective
-- name    : GlobalTheory.ChowIncl.irreducible_rename_of_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:43:04.986175+00:00
-- url     : https://prove2.me/theorems/7da7d95f-d143-5b25-afa8-53c3bec86ccb
-- title:
--   Chow Incl: irreducible rename of injective
-- statement:
--   The Chow Incl construction uses the irreducible rename of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitution.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormCoordinateSubstitution.lean#L72-L83

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_49.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormCoordinateSubstitution
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChowIncl
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
variable {K : Type} [Field K] {N n : ℕ}

theorem GlobalTheory.ChowIncl.irreducible_rename_of_injective {σ τ : Type} {e : σ → τ} (he : Function.Injective e)
    {f : MvPolynomial σ K} (hf : Irreducible f) : Irreducible (rename e f) := by sorry
