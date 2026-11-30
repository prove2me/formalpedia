-- Prove2me | Theorems.hex_56.hex_b1.Thm_CyclicForrelation_Even_mask_flip_bijection
-- name    : CyclicForrelation.Even.mask_flip_bijection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:56.492799+00:00
-- url     : https://prove2.me/theorems/56b117eb-279e-5cad-af3d-7fd4de8f4a78
-- title:
--   Mask-flip symmetry hiding non-collision signs
-- statement:
--   Fix $m\ge2$, shifts $t\in G^{m-1}$, a final sign function $B:G\to\{\pm1\}$ and a query list $L$. Consider Construction 2 with final oracle $F(y)=B(y)\prod_{j}A_j(y+t_j)$. Let $y$ be **a queried collision location** for shifts $t$ when $(2m-1,y)\in L$ and $(2j+1,\,y+t_j)\in L$ for every $0\le j<m-1$ (zero-based oracle indices: the mask $A_j$ sits at position $2j+1$, the final oracle at position $2m-1$). Let $B_C(y)=B(y)$ at queried collision locations and $B_C(y)=+1$ elsewhere.
--
--   Then there is a bijection $\Phi$ of the set of mask tuples $A=(A_0,\dots,A_{m-2})$ such that for every $A$, the answers on $L$ to the instance $(t,\Phi(A),B)$ coincide with the answers on $L$ to the instance $(t,A,B_C)$.
--
--   This is the exact form of footnote 5: at a queried final location that is not a collision, some mask value $A_j(y+t_j)$ is unqueried, and flipping it absorbs the sign $B(y)$ without changing any other answer. Consequently the answer distribution depends on $B$ only through its values at queried collision locations.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 12, footnote 5 (proof of Theorem 4).

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even

/-- Footnote 5 of the proof of Theorem 4, as an exact symmetry: for fixed shifts t, query list L
and final sign function B, there is a bijection Φ of the mask functions such that the answers
on L to (t, Φ A, B) coincide with the answers to (t, A, B_C), where B_C keeps B only at
queried collision locations y and is +1 (false) elsewhere. -/
theorem mask_flip_bijection (n m : ℕ) (hm : 2 ≤ m) (L : List (Fin (2 * m) × Cube n))
    (t : Fin (m - 1) → Cube n) (B : Cube n → Bool) :
    ∃ Φ : (Fin (m - 1) → Cube n → Bool) ≃ (Fin (m - 1) → Cube n → Bool),
      ∀ A, L.map (fun p => plantedTuple t (Φ A) B p.1 p.2) =
        L.map (fun p => plantedTuple t A (fun y =>
          if ((⟨2 * m - 1, by omega⟩, y) ∈ L ∧
            ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)
          then B y else false) p.1 p.2) := by sorry

end CyclicForrelation.Even
