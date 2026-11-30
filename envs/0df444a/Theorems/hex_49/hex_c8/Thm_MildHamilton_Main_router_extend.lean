-- Prove2me | Theorems.hex_49.hex_c8.Thm_MildHamilton_Main_router_extend
-- name    : MildHamilton.Main.router_extend
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:05:05.920158+00:00
-- url     : https://prove2.me/theorems/49c80c9d-28aa-5a77-bffa-e223776cd506
-- title:
--   Extending a terminal of a Hamilton router by a path
-- statement:
--   Let $W$ be the vertex set of an $A,B$-Hamilton-router in a directed graph with edge relation $r$.
--
--   1. If $a\in A$ and $\ell$ is an $r$-path from a vertex $a'$ to $a$ whose vertices other than $a$ avoid $W$, then $W\cup V(\ell)$ is an $\bigl(A\setminus\{a\}\cup\{a'\}\bigr),B$-Hamilton-router.
--   2. If $b\in B$ and $\ell$ is an $r$-path from $b$ to a vertex $b'$ whose vertices other than $b$ avoid $W$, then $W\cup V(\ell)$ is an $A,\bigl(B\setminus\{b\}\cup\{b'\}\bigr)$-Hamilton-router.
--
--   Prepending or appending a path to the router path through a terminal does not change the cyclic structure. This is used to connect the terminals of comparators found in the reservoir to the prescribed terminal layers (Lemma 4.7, pp. 10-11) and, with a path of chosen length, to repair divisibility in the proof of Theorem 1.3 (p. 12).
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Definition 4.1 (p. 7), proof of Lemma 4.7 (pp. 10-11) and divisibility remark (p. 12)

import Mathlib
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router

namespace MildHamilton.Main

/-- Extending a terminal of a Hamilton router by a path: on the input side, a path `l` from a new vertex
`a'` to `a ∈ A`; on the output side, a path `l` from `b ∈ B` to a new vertex `b'`; the other vertices of
`l` avoid `W`. -/
theorem router_extend {V : Type*} [DecidableEq V] (r : V → V → Prop) (W A B : Finset V)
    (hR : IsHamiltonRouter r W A B) :
    (∀ (a a' : V) (l : List V), a ∈ A → IsRPath r a' a l → (∀ x ∈ l, x ≠ a → x ∉ W) →
      IsHamiltonRouter r (W ∪ l.toFinset) (insert a' (A.erase a)) B) ∧
    (∀ (b b' : V) (l : List V), b ∈ B → IsRPath r b b' l → (∀ x ∈ l, x ≠ b → x ∉ W) →
      IsHamiltonRouter r (W ∪ l.toFinset) A (insert b' (B.erase b))) := by sorry

end MildHamilton.Main
