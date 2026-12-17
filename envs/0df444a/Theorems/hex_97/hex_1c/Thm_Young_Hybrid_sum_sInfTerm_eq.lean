-- Prove2me | Theorems.hex_97.hex_1c.Thm_Young_Hybrid_sum_sInfTerm_eq
-- name    : Young.Hybrid.sum_sInfTerm_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:29.211805+00:00
-- url     : https://prove2.me/theorems/971c57d0-1402-5a0f-99e1-290057f09777
-- title:
--   Diagonal plus sign symmetry
-- statement:
--   **Diagonal plus sign symmetry**: $\sum _{x,y} = \sum _x (x, x) + 2 Re O₊$. On pairs, $a_1b_2 = a_2b_1$ forces $x = y$, and the terms with $a_1b_2 < a_2b_1$ are the conjugates of those with $a_1b_2 > a_2b_1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInfty`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInfty.lean#L204-L245

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_sInfTerm_eq (w : YWeight) (T N : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) :
    ∑ x ∈ pairs N, ∑ y ∈ pairs N, sInfTerm w T m α x y =
      ∑ x ∈ pairs N, sInfTerm w T m α x x + ((2 * (offPlus w T N m α).re : ℝ) : ℂ) := by sorry
