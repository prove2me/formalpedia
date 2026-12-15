-- Prove2me | Theorems.hex_99.hex_da.Thm_OAI_NumberTheory_Transcendence_PadicLogarithms_algebraicIndependent_logarithms
-- name    : OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T17:39:16.87494+00:00
-- url     : https://prove2.me/theorems/99da0723-9cc3-5e9e-a29a-893c258d1415
-- title:
--   Theorem 1.1 — weak p-adic Schanuel conjecture for logarithms
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1** (Weak $p$-adic Schanuel conjecture for logarithms). For every such $p$ and $\iota_p$, let $\alpha_1, \dots, \alpha_s \in \overline{\mathbf{Q}}^\times$ and put $L_i = \log_p \iota_p(\alpha_i)$. If $L_1, \dots, L_s$ are linearly independent over $\mathbf{Q}$, they are algebraically independent over $\iota_p(\overline{\mathbf{Q}})$. In particular, $\{\log_p \ell : \ell \text{ a rational prime}, \ell \neq p\}$ is algebraically independent over $\iota_p(\overline{\mathbf{Q}})$.”
--
--   The statement: for every prime $p$, every index type `ι` and every family `a : ι → ℂ_[p]` of nonzero elements, each algebraic over $\mathbb{Q}$, if the family `log ∘ a` of their normalized $p$-adic logarithms (`PadicComplex.log` of the bundle) is linearly independent over $\mathbb{Q}$, then it is algebraically independent over `cpAlg p`, the subfield of `ℂ_[p]` of elements algebraic over $\mathbb{Q}$.
--
--   *Formalization note.* The Lean departs from the printed sentence in three ways.
--   - The nonzero algebraic numbers $\iota_p(\alpha_i)$ are given directly as elements of `ℂ_[p]` that are algebraic over $\mathbb{Q}$, and $\iota_p(\overline{\mathbf{Q}})$ is `cpAlg p`; so no embedding $\iota_p$ appears.
--   - The family is indexed by an arbitrary type `ι` in `Type` rather than by $1, \dots, s$.
--   - The “In particular” sentence, about the logarithms of the rational primes $\ell \ne p$, is not stated: the statement does not assert that these logarithms are linearly independent over $\mathbb{Q}$, which that sentence uses.
--
--   Which function `log` is, and that the bundle does not prove it exists or is unique, is explained in the bundle's note.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross–Kuz’min, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf, p. 1, Theorem 1.1 (first assertion); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicLogarithms.lean (result family 382), Apache License 2.0

import Definitions.hex_d8.hex_57.Def_PadicLogarithms

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial

attribute [local instance 2000] Valued.completable

theorem algebraicIndependent_logarithms :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a) := by
  sorry

end OAI.NumberTheory.Transcendence.PadicLogarithms
