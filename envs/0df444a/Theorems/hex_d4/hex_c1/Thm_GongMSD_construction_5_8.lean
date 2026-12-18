-- Prove2me | Theorems.hex_d4.hex_c1.Thm_GongMSD_construction_5_8
-- name    : GongMSD.construction_5_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:10.491897+00:00
-- url     : https://prove2.me/theorems/d4c170f0-6506-598b-a96c-b8ea0fc28c3e
-- title:
--   Construction 5.8 — $24CCZ\to4CCZ$ at $d=3$ from the Klein quartic over $\mathbb F_8$, with the uniqueness of the logical set
-- statement:
--   Over $\mathbb F_8$, take the 24 points of $\mathbb P^2(\mathbb F_8)$ on the Klein quartic $Y^3Z+X^3Y+Z^3X=0$, each represented with first nonzero coordinate $1$. The rows $\mathrm{ev}(X^1Y^2Z^5),\mathrm{ev}(X^2Y^5Z^1),\mathrm{ev}(X^5Y^1Z^2),\mathrm{ev}(X^5Y^5Z^5)$ (logical) and $\mathrm{ev}(X),\mathrm{ev}(Y),\mathrm{ev}(Z)$ (stabilizers) form an X-generator matrix that satisfies Eq. (41) with $k=4$ (so transversal $U_7$ implements logical $U_7^{\otimes4}$, Lemma 4.2) and has Z-distance $3$. Among the monomials $X^aY^bZ^c$ with $0\le a,b,c\le6$ and $a+b+c\equiv1\pmod7$, exactly 16 give a valid single logical row with the three stabilizers, and every set of such monomials that jointly satisfies Eq. (41) with the stabilizers has at most 4 elements, with equality only for $\{(1,2,5),(2,5,1),(5,1,2),(5,5,5)\}$.
--
--   Differences from the source:
--   - reading: $d=3$ in the title, "dual distance at least three" in the text → Z-distance exactly $3$; reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - reading: "the unique solution" of the maximum independent set problem → every compatible set has at most 4 elements and the printed set is the only one with 4; reason: this is the uniqueness of the maximum compatible set; compatibility of a set implies each element is a candidate
--   - encoding: normalization of the homogeneous evaluations (p. 48) → canonical representatives (first nonzero coordinate $1$); reason: the paper's normalization: divide by $\alpha^d$, $\alpha$ the first nonzero coordinate
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 5.8, p. 48

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

open Classical in
/-- **Construction 5.8** (`24CCZ → 4CCZ` at `d = 3`; arXiv:2608.09727v1, p. 48). On the 24 points of
`P²(F_8)` on the Klein quartic `Y³Z + X³Y + Z³X = 0` (canonical representatives), the rows
`ev(X¹Y²Z⁵), ev(X²Y⁵Z¹), ev(X⁵Y¹Z²), ev(X⁵Y⁵Z⁵)` (logical) and `ev(X), ev(Y), ev(Z)` form an X-generator
matrix satisfying Eq. (41) with `k = 4` and Z-distance `3`. Among the monomials `X^aY^bZ^c`,
`0 ≤ a,b,c ≤ 6`, `a+b+c ≡ 1 (mod 7)`, exactly 16 form a valid logical row alone with the stabilizers,
and the printed four are the unique largest jointly compatible set. -/
theorem construction_5_8 :
    IsXGenerator (mat58gen (F := BinField 3) exps58) 4 ∧ Eq41 (mat58gen (F := BinField 3) exps58) 4 ∧
      zDistance (mat58gen (F := BinField 3) exps58) 4 = 3 ∧
      (Finset.univ.filter fun e : Fin 3 → Fin 7 =>
          (∑ i, (e i).val) % 7 = 1 ∧
            Eq41 (mat58gen (F := BinField 3) (r := 1) fun _ i => (e i).val) 1).card = 16 ∧
      ∀ (r : ℕ) (E : Fin r → Fin 3 → ℕ), Function.Injective E → (∀ t i, E t i ≤ 6) →
        (∀ t, (∑ i, E t i) % 7 = 1) → Eq41 (mat58gen (F := BinField 3) E) r →
          r ≤ 4 ∧ (r = 4 → Set.range E = Set.range exps58) := by sorry

end GongMSD
