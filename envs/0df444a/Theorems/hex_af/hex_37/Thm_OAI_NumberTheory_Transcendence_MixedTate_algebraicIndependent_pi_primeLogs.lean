-- Prove2me | Theorems.hex_af.hex_37.Thm_OAI_NumberTheory_Transcendence_MixedTate_algebraicIndependent_pi_primeLogs
-- name    : OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T17:09:22.138592+00:00
-- url     : https://prove2.me/theorems/af37e4c2-bb0d-5914-9490-88c3f4dddf0f
-- title:
--   Corollary 1.3 — $\pi$ and the real logarithms of all primes are algebraically independent
-- statement:
--   OpenAI, p. 3: “**Corollary 1.3** (Logarithms and four exponentials). … *In particular, $\pi$ and the real logarithms of all primes are algebraically independent.*”
--
--   The statement: the family indexed by `Option Nat.Primes` whose entry at `none` is $\pi$ and whose entry at `some p` is the real logarithm $\log p$ of the prime $p$, all regarded as complex numbers, is algebraically independent over $\overline{\mathbb{Q}}$ (`algebraicClosure ℚ ℂ`).
--
--   *Formalization note.* As for the other statement of this corollary about algebraic independence, the sentence names no field and the Lean takes $\overline{\mathbb{Q}}$, the field of the paper's proof; the family is the infinite one indexed by all primes together with $\pi$. The statement carries the declaration `attribute [-instance] instCommCStarAlgebraComplex` of OpenAI's file.
-- source:
--   OpenAI, Schanuel's conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf, p. 3, Corollary 1.3; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ComplexLogarithms.lean (result family 382), Apache License 2.0

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace OAI.NumberTheory.Transcendence.MixedTate

attribute [-instance] instCommCStarAlgebraComplex

local notation "ℚ̄" => algebraicClosure ℚ ℂ

theorem algebraicIndependent_pi_primeLogs :
    AlgebraicIndependent ℚ̄ (fun i : Option Nat.Primes =>
      Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate
