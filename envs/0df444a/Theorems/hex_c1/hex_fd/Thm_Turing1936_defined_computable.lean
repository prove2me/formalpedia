-- Prove2me | Theorems.hex_c1.hex_fd.Thm_Turing1936_defined_computable
-- name    : Turing1936.defined_computable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:17.393739+00:00
-- url     : https://prove2.me/theorems/c1fd79af-45eb-58aa-abe8-a61a99513c7b
-- title:
--   Sequences defined by axioms (§9 II) (corrected: 𝔄 defines α only if the other figure's formula is unprovable) — a sequence defined by an axiom 𝔄 is computable
-- statement:
--   If a formula $\mathfrak A$ defines the sequence $\alpha$ — $\mathfrak A\to P$ is provable, $-\mathfrak A$ is not, and for every $n$ the formula $(A_n)\ \mathfrak A\ \&\ F^{(n)}\to G_\alpha(u^{(n)})$ is provable exactly when the $n$-th figure of $\alpha$ is $1$ and $(B_n)\ \mathfrak A\ \&\ F^{(n)}\to(-G_\alpha(u^{(n)}))$ exactly when it is $0$ — then $\alpha$ is computable.
--
--   Differences from the source:
--   - correction: '𝔄 defines α': −𝔄 not provable and, for each n, one of (Aₙ), (Bₙ) provable → DefinesSeq: (Aₙ) provable iff the n-th figure is 1 and (Bₙ) provable iff it is 0 (so the formula of the other figure is unprovable); reason: as printed the claim is false: 𝔄 = P & −F(u,u′) & G_α(u) is consistent and proves (A₀) and both (Aₙ), (Bₙ) for n ≥ 1, so it 'defines' every sequence beginning with 1, including non-computable ones; the paper's machine 𝒦_α (p. 253) needs exactly that the wrong formula is never found
--   - generalization: 'the terms of 𝔄 must include the necessary parts of the Peano axioms, viz. P' → 𝔄 → P is provable; reason: an axiom with P among its conjuncts proves 𝔄 → P, so the statement specializes to the paper's
--   - encoding: the x-th figure of α, x a non-negative integer u, u′, u″, … → Lean figure α n ↔ G_α(u⁽ⁿ⁾), n = 0, 1, …; reason: u is the first non-negative integer
--   - reading: provable in the restricted functional calculus 𝔎 (Hilbert–Ackermann 1931, ch. 3) → Provable: tautology instances, H–A axioms (e) (x)A→A(y) and (f) A(y)→(∃x)A, modus ponens, rules (γ); formulas over predicate variables of every arity, no equality or function symbols, free variables allowed; reason: same provable formulae as H–A's calculus (both are complete for first-order logic without equality); H–A's substitution rules are admissible for the schematic axioms
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, A sequence defined by an axiom is computable (§9 II), p. 253

import Mathlib
import Definitions.hex_47.hex_d7.Def_Turing1936_Defines

/-!
# Turing (1936/37): `Turing1936.defined_computable`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- A sequence defined by an axiom is computable (§9 II, p. 253): if a formula `𝔄` defines the
sequence `α` (in the sense of §9 II, as corrected in `DefinesSeq`), then `α` is computable. -/
theorem defined_computable (A : Formula) (α : ℕ → Bool) (h : DefinesSeq A α) :
    ComputableSeq α := by sorry

end Turing1936
