-- Prove2me | Theorems.hex_50.hex_80.Thm_LIDT_MIPStarRE_LDT_Preliminaries_fourier_fact_vector
-- name    : LIDT.MIPStarRE.LDT.Preliminaries.fourier_fact_vector
-- status  : Proved
-- author  : @Dengnifer
-- created : 2026-10-27T17:19:09.275621+00:00
-- url     : https://prove2.me/theorems/5080a008-d699-48e5-baa6-2db6318f7289
-- title:
--   Fourier Fact Vector
-- statement:
--   **A finite-field vector character averages to zero away from the zero vector.**
--
--   For a vector `v : Fin m -> F`, average the vector Fourier character at `v` applied to a uniformly sampled vector `u`. The average detects exactly whether `v` is the zero vector:
--
--   $$
--   \mathbb E_{u\in(F^m)}\,\operatorname{ffVecChar}(v,u)
--   =\begin{cases}1,&v=0,\\0,&v\ne0.\end{cases}
--   $$
--
--   This is the coordinatewise finite-field Fourier orthogonality identity. It supplies the vector-valued companion to the scalar fact for higher-dimensional polynomial calculations.
--
--   Formalization credit: Sirui Lu, Ruixuan Deng, Yanqiao Zhu, and Zhengfeng Ji (arXiv:2609.19814). Mathematical source: Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, and Henry Yuen (arXiv:2009.12982).
--
--   **Formalization Note.** The source declaration is `MIPStarRE.LDT.Preliminaries.fourier_fact_vector`; its Lean statement gives the exact quantifier order and all boundary hypotheses.
-- source:
--   https://github.com/LionSR/MIPStarRE/blob/f382c801026f53a9efc260fdee707cb35e0adb15/MIPStarRE/LDT/Preliminaries/FiniteFields.lean#L191-L213

import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_6a.Def_LIDT_MIPStarRE_LDT_Preliminaries_FiniteFields
import Mathlib
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

open LIDT
/-!
# Finite fields and Fourier orthogonality

This file formalizes the finite-field trace and the two Fourier orthogonality facts
from `references/ldt-paper/preliminaries.tex` (lines 15–83).

## Main results

* `fourier_fact_scalar` (`prop:fourier-fact-scalar`):
  `𝔼_{x ∈ 𝔽_q} ω^{tr[x·a]} = 1 if a = 0, 0 otherwise`
* `fourier_fact_vector` (`prop:fourier-fact-vector`):
  Vector version over `𝔽_q^m`.

## References

* `references/ldt-paper/preliminaries.tex`, lines 15–83
-/

@[expose] public section

open scoped BigOperators

open LIDT.MIPStarRE.LDT.Preliminaries

open MIPStarRE.LDT



-- The Fourier section uses `[Fintype F]` (rather than `[Finite F]` as in the Trace section)
-- because `AddChar.expect_eq_ite` requires a `Fintype` instance. Downstream users with
-- only `[Finite F]` can obtain `Fintype` via `Fintype.ofFinite`.
variable {p : ℕ} [Fact p.Prime]
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]












variable {m : ℕ}

-- We define `ffDotProduct` directly rather than reusing `Matrix.dotProduct` to avoid
-- pulling in the full `Mathlib.Data.Matrix.Basic` import. The definitions are identical.

theorem LIDT.MIPStarRE.LDT.Preliminaries.fourier_fact_vector (v : Fin m → F) :
    𝔼 u : (Fin m → F), _root_.LIDT.MIPStarRE.LDT.Preliminaries.ffVecChar (p := p) (F := F) v u =
      if v = 0 then (1 : ℂ) else 0 := by sorry
