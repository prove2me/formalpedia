-- Prove2me | Theorems.hex_87.hex_0c.Thm_GlobalTheory_PD_mul_mem_omA_of_mem_rA
-- name    : GlobalTheory.PD.mul_mem_omA_of_mem_rA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:54:43.110081+00:00
-- url     : https://prove2.me/theorems/870cb8cc-0fb2-5c47-94a8-78825460ff73
-- title:
--   PD: mul mem om A of mem r A
-- statement:
--   The PD construction uses the mul mem om A of mem r A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulMemOmAOfMemRA.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulMemOmAOfMemRA.lean#L27-L32

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_45.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemOmAOfMemRA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} {x : Fin (d + 1) → F}

theorem GlobalTheory.PD.mul_mem_omA_of_mem_rA {J : Finset (Fin (d + 1))} {r y : F} (hr : r ∈ rA k x J) (hy : y ∈ omA k x J) :
    r * y ∈ omA k x J := by sorry
