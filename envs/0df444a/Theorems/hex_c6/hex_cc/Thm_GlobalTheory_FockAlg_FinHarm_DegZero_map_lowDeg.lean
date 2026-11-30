-- Prove2me | Theorems.hex_c6.hex_cc.Thm_GlobalTheory_FockAlg_FinHarm_DegZero_map_lowDeg
-- name    : GlobalTheory.FockAlg.FinHarm.DegZero.map_lowDeg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:21:27.278012+00:00
-- url     : https://prove2.me/theorems/c6ccd315-e649-55c0-aaa6-08eede67b24b
-- title:
--   Deg Zero: map low Deg
-- statement:
--   The Deg Zero construction uses the map low Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicMemFiniteDimensionalCompactStable.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicMemFiniteDimensionalCompactStable.lean#L32-L36

import Mathlib
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_b1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicMemFiniteDimensionalCompactStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmStable MvPolynomial
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.FinHarm
variable {σ : Type}

theorem GlobalTheory.FockAlg.FinHarm.DegZero.map_lowDeg {K : Module.End ℂ (MvPolynomial σ ℂ)} (hK : DegZero K) (N : ℕ)
    {P : MvPolynomial σ ℂ} (hP : P ∈ lowDeg σ N) : K P ∈ lowDeg σ N := by sorry
