-- Prove2me | Theorems.hex_b6.hex_f4.Thm_GlobalTheory_LogU_defect_mem
-- name    : GlobalTheory.LogU.defect_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:46:47.671367+00:00
-- url     : https://prove2.me/theorems/b6f4dd16-5975-5777-9c49-d2ea87c427ff
-- title:
--   Log U: defect mem
-- statement:
--   The Log U construction uses the defect mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAcrisLogOneAddAddOfMul.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAcrisLogOneAddAddOfMul.lean#L15-L45

import Mathlib
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisEqZeroOfForallDvd
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisLogOneAdd
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_da.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogDefectCoeffEqZeroStatement
import Definitions.hex_e3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvdStatement
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAcrisLogOneAddAddOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.LogU

theorem GlobalTheory.LogU.defect_mem {R : Type} [CommRing R] (S : Subring R) (a b : R)
    (ha : ∀ i : ℕ, ∃ g ∈ S, ((i.factorial : ℕ) : R) * g = a ^ i)
    (hb : ∀ j : ℕ, ∃ g ∈ S, ((j.factorial : ℕ) : R) * g = b ^ j) (n : ℕ) :
    ∃ e ∈ S, truncLogF n (a + b + a * b) - truncLogF n a - truncLogF n b =
      ((n.factorial * ((n - 1) / 2).factorial : ℕ) : R) * e := by sorry
