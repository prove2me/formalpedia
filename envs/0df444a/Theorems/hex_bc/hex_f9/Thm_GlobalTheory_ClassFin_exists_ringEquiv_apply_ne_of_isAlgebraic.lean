-- Prove2me | Theorems.hex_bc.hex_f9.Thm_GlobalTheory_ClassFin_exists_ringEquiv_apply_ne_of_isAlgebraic
-- name    : GlobalTheory.ClassFin.exists_ringEquiv_apply_ne_of_isAlgebraic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:24.910319+00:00
-- url     : https://prove2.me/theorems/bcf9865f-1594-4a7d-b289-62327fb42f7f
-- title:
--   Class Fin: exists ring Equiv apply ne of is Algebraic
-- statement:
--   The Class Fin construction uses the exists ring Equiv apply ne of is Algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRingEquivApplyNeOfIsAlgebraic.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRingEquivApplyNeOfIsAlgebraic.lean#L9-L15

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingEquivApplyNeOfIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.exists_ringEquiv_apply_ne_of_isAlgebraic :
    ∀ z : ℂ, IsAlgebraic ℚ z → (∀ q : ℚ, z ≠ q) → ∃ σ : ℂ ≃+* ℂ, σ z ≠ z := by sorry
