-- Prove2me | Theorems.hex_d2.hex_a0.Thm_GlobalTheory_KZ_ES_JStab_eps_eOm_of_alg
-- name    : GlobalTheory.KZ.ES.JStab.eps_eOm_of_alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:40:39.758526+00:00
-- url     : https://prove2.me/theorems/d2a05abd-f873-42d3-aa4f-04a8564bc484
-- title:
--   JStab: eps e Om of alg
-- statement:
--   The JStab construction uses the eps e Om of alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSlTwoIntSmulOfFixesJK.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSlTwoIntSmulOfFixesJK.lean#L11-L31

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_45.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSlTwoIntSmulOfFixesJK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.JStab

theorem GlobalTheory.KZ.ES.JStab.eps_eOm_of_alg {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ)
    (x : ℚ) : ε (eOm ε x) = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by sorry
