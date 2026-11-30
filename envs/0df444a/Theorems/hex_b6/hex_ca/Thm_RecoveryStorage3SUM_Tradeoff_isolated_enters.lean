-- Prove2me | Theorems.hex_b6.hex_ca.Thm_RecoveryStorage3SUM_Tradeoff_isolated_enters
-- name    : RecoveryStorage3SUM.Tradeoff.isolated_enters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:59:58.532306+00:00
-- url     : https://prove2.me/theorems/b6ca6b2c-932e-4c86-9962-70b6b431f77d
-- title:
--   Lemma 4.7: an isolated first coordinate is revealed by the inverter
-- statement:
--   Isolation step in the proof of Lemma 4.7 (coordinate discovery), p.12.
--
--   Let $M=M_r\subseteq\mathbb Z^2$ be the unmarked pairs of the residue class $r$, let $A_i$ be the part of the partition containing $a$, and let $(a,b)\in M$ with $a\in A_i$. Say that $a$ is *isolated* if no other first coordinate occurring in $M$ lies in $A_i$, i.e. every $x\in M$ with $x_1\in A_i$ has $x_1=a$. Then the preimage of $r$ under $G_i$,
--
--   $$P=M\cap(A_i\times B)=\{x\in M:\ x_1\in A_i\},$$
--
--   is nonempty, and every element of $P$ has first coordinate $a$.
--
--   Consequently, the Fiat–Naor inverter queried on $r$ returns some $x\in P$, its first coordinate is $a$, and $a$ enters $\widehat A$.
--
--   **Formalization Note** The preimage under the padded map is identified with $M\cap(A_i\times B)$ (see `Tradeoff.padded_residue`); the second coordinates are taken from $B$ implicitly through $M$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.7 (isolated coordinates), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.7, p.12: if the first coordinate `a` of a pair `(a, b) ∈ M_r` is isolated in
its part `A_i` (no other first coordinate of `M_r` lies in `A_i`), then the preimage
`M_r ∩ (A_i × B)` of `r` under `G_i` is nonempty and all of its elements have first coordinate `a`,
so any answer of the inverter on `r` reveals `a`, which then enters `Â`. -/
theorem isolated_enters (M : Finset (ℤ × ℤ)) (Ai : Finset ℤ) (a b : ℤ) (hab : (a, b) ∈ M)
    (ha : a ∈ Ai) (hiso : ∀ x ∈ M, x.1 ∈ Ai → x.1 = a) :
    (M.filter (fun x => x.1 ∈ Ai)).Nonempty ∧ ∀ y ∈ M.filter (fun x => x.1 ∈ Ai), y.1 = a := by sorry

end RecoveryStorage3SUM.Tradeoff
