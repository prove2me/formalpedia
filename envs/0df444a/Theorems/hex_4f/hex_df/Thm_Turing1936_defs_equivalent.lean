-- Prove2me | Theorems.hex_4f.hex_df.Thm_Turing1936_defs_equivalent
-- name    : Turing1936.defs_equivalent
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:12.937139+00:00
-- url     : https://prove2.me/theorems/4fdfaa24-dd1e-56f1-a43f-e9a645492acd
-- title:
--   Two definitions of a computable function (§10) (corrected: contradiction-free = no 𝔄 & F⁽ᴺ⁾ refutable) — γ(α,n)-computability and axiomatic computability agree
-- statement:
--   A function $\varphi$ of an integral variable is computable in the first sense ($\varphi(n)=\gamma(\alpha,n)$ for all $n$, for some computable $\alpha$ in which $0$ appears infinitely often) if and only if it is computable in the second sense (there is a contradiction-free axiom $\mathfrak A_\varphi$ with $\mathfrak A_\varphi\to P$ provable such that for each $n$ some $\mathfrak A_\varphi\ \&\ F^{(N)}\to H(u^{(n)},u^{(\varphi(n))})$ is provable, and for each $m\neq\varphi(n)$ some $\mathfrak A_\varphi\ \&\ F^{(N')}\to(-H(u^{(n)},u^{(m)}))$ is provable).
--
--   Differences from the source:
--   - correction: 'contradiction-free axiom 𝔄_φ' (§10, p. 254), i.e. −𝔄_φ not provable → ContradictionFree 𝔄: no 𝔄 & F⁽ᴺ⁾ is refutable (N = 0 is the paper's condition); reason: with only −𝔄 unprovable, 𝔄 = P & −F(u,u′) proves every 𝔄 & F⁽ᴺ⁾ → … for N ≥ 1, so every φ : ℕ → ℕ would be computable in the second sense; 𝔄 is only ever used with F⁽ᴺ⁾
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - encoding: integers n, φ(n) → n, φ(n) ∈ ℕ; reason: §10's integral variable ranges over non-negative integers (u, u′, u″, … are the non-negative integers of P)
--   - reading: provable in the restricted functional calculus 𝔎 (Hilbert–Ackermann 1931, ch. 3) → Provable: tautology instances, H–A axioms (e) (x)A→A(y) and (f) A(y)→(∃x)A, modus ponens, rules (γ); formulas over predicate variables of every arity, no equality or function symbols, free variables allowed; reason: same provable formulae as H–A's calculus (both are complete for first-order logic without equality); H–A's substitution rules are admissible for the schematic axioms
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, Equivalence of the two definitions of a computable function (§10), p. 254

import Mathlib
import Definitions.hex_47.hex_d7.Def_Turing1936_Defines

/-!
# Turing (1936/37): `Turing1936.defs_equivalent`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Equivalence of the two definitions of a computable function of an integral variable (§10,
p. 254): `φ` is computable in the first sense (`φ(n) = γ(α, n)` for a computable `α` with
infinitely many `0`s) iff it is computable in the second (axiomatic) sense. -/
theorem defs_equivalent (φ : ℕ → ℕ) : CompFn φ ↔ CompFnAx φ := by sorry

end Turing1936
