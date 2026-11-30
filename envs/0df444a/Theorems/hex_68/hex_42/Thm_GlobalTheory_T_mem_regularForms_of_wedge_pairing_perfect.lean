-- Prove2me | Theorems.hex_68.hex_42.Thm_GlobalTheory_T_mem_regularForms_of_wedge_pairing_perfect
-- name    : GlobalTheory.T.mem_regularForms_of_wedge_pairing_perfect
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:13:50.82598+00:00
-- url     : https://prove2.me/theorems/68424459-b2c6-4ea8-8f6e-1247f10a8079
-- title:
--   T: mem regular Forms of wedge pairing perfect
-- statement:
--   The T construction uses the mem regular Forms of wedge pairing perfect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRegularFormsOfWedgePairingPerfectStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRegularFormsOfWedgePairingPerfectStatement.lean#L7-L8

import Mathlib
import Definitions.hex_68.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRegularFormsOfWedgePairingPerfect
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_65.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRegularFormsOfWedgePairingPerfectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_regularForms_of_wedge_pairing_perfect : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (B : Subalgebra k K) [IsFractionRing B K] [Algebra.Smooth k B] (d p q : ℕ), Module.finrank K Ω[K⁄k] = d → p + q = d → ∀ y ∈ ⋀[K]^q Ω[K⁄k], (∀ a ∈ omB k K B p, a * y ∈ omB k K B d) → y ∈ omB k K B q := by sorry
