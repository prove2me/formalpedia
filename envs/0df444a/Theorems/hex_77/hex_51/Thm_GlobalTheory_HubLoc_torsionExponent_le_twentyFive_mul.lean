-- Prove2me | Theorems.hex_77.hex_51.Thm_GlobalTheory_HubLoc_torsionExponent_le_twentyFive_mul
-- name    : GlobalTheory.HubLoc.torsionExponent_le_twentyFive_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:07:30.62815+00:00
-- url     : https://prove2.me/theorems/7751c203-2125-579a-af4b-1c9cb1154812
-- title:
--   Hub Loc: torsion Exponent le twenty Five mul
-- statement:
--   The Hub Loc construction uses the torsion Exponent le twenty Five mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionExponentLeTwentyFiveMul.lean#L38-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionExponentLeTwentyFiveMul.lean#L38-L59

import Mathlib
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_8c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionExponentLeTwentyFiveMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.HubLoc Module
open GlobalTheory GlobalTheory.HubLoc
open NumberField IsDedekindDomain Module

theorem GlobalTheory.HubLoc.torsionExponent_le_twentyFive_mul :
    ∀ (l N : ℕ) (L : ℝ), 2 ≤ l → 1 ≤ N → 1 ≤ L →
      ((5 + Nat.log l (2 * (⌊2 * Real.exp L⌋₊ + 1)) +
        N * (4 + 2 * Nat.log l (2 * (⌊2 * Real.exp L⌋₊ + 1))) : ℕ) : ℝ) ≤ 25 * N * L := by sorry
