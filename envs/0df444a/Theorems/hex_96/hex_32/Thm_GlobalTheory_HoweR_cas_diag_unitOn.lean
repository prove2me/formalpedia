-- Prove2me | Theorems.hex_96.hex_32.Thm_GlobalTheory_HoweR_cas_diag_unitOn
-- name    : GlobalTheory.HoweR.cas_diag_unitOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:57:00.178156+00:00
-- url     : https://prove2.me/theorems/9632e611-8106-5f6c-b54c-244a4f475c88
-- title:
--   Howe R: cas diag unit On
-- statement:
--   The Howe R construction uses the cas diag unit On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDiagonalFibreCasimirEigenNonnegRealUnitary.lean#L9-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDiagonalFibreCasimirEigenNonnegRealUnitary.lean#L9-L86

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalFibreCasimirEigenNonnegRealUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.cas_diag_unitOn (ι M : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] (s : ι → Bool)
    (F : ι → ι → Module.End ℂ M) (U : Submodule ℂ M) (hU : UnitOn s F U) :
    (∀ (c : ℂ), ∀ v ∈ U, v ≠ 0 → cas s F v = c • v → c.im = 0 ∧ 0 ≤ c.re) ∧
      (U ≠ ⊥ → ∃ (ω : ℝ) (v : M), v ∈ U ∧ v ≠ 0 ∧ cas s F v = (ω : ℂ) • v) := by sorry
