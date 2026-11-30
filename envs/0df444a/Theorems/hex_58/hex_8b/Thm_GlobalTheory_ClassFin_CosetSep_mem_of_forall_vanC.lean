-- Prove2me | Theorems.hex_58.hex_8b.Thm_GlobalTheory_ClassFin_CosetSep_mem_of_forall_vanC
-- name    : GlobalTheory.ClassFin.CosetSep.mem_of_forall_vanC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:15:59.955314+00:00
-- url     : https://prove2.me/theorems/588bc42f-beb4-54a1-86c5-07b8f615f6cf
-- title:
--   Coset Sep: mem of forall van C
-- statement:
--   The Coset Sep construction uses the mem of forall van C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsLeftInvariantPolySeparatingCoset.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsLeftInvariantPolySeparatingCoset.lean#L72-L80

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftInvariantPolySeparatingCoset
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
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.CosetSep
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.CosetSep.mem_of_forall_vanC {Γ : Set (Matrix ι ι ℂ)} (hΓ : IsQGroup Γ) {z : Matrix ι ι ℂ}
    (hz : ∀ f ∈ vanC Γ, evC f z = 0) : z ∈ Γ := by sorry
