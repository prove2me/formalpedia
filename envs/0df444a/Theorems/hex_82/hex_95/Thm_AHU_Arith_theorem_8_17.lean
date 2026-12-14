-- Prove2me | Theorems.hex_82.hex_95.Thm_AHU_Arith_theorem_8_17
-- name    : AHU.Arith.theorem_8_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:57:07.206693+00:00
-- url     : https://prove2.me/theorems/82959350-4b13-5a05-bcff-d6c8621c3768
-- title:
--   Theorem 8.17 (corrected: HGCD returns R early after line 5 and splits at x^{2m−DEG(e)} in lines 7–8) — HGCD(a0, a1) = R_{0,l(n/2)}
-- statement:
--   Let $a_0,a_1$ be polynomials over a field with $\mathrm{DEG}(a_0)=n\ge1$ and $\mathrm{DEG}(a_1)<n$. Then the half-GCD procedure of Fig. 8.7, corrected by (5a) returning $R$ when $\mathrm{DEG}(e)\le\mathrm{DEG}(a_0)/2$ after line 5 and (7–8) splitting $e$ and $f$ at $x^{2m-\mathrm{DEG}(e)}$ instead of $x^{\lfloor m/2\rfloor}$, terminates on $(a_0,a_1)$ and returns exactly $R_{0,l(n/2)}$ of the remainder sequence of $(a_0,a_1)$, i.e. the matrix with $R_{0,l(n/2)}[a_0;a_1]=[a_{l};a_{l+1}]$ where $a_l$ is the last remainder of degree $>n/2$.
--
--   Differences from the source:
--   - correction: HGCD as printed in Fig. 8.7 (lines 1–11) → HGCDCorrected: line 5a "if DEG(e) ≤ DEG(a_0)/2 then return R" inserted, and lines 7–8 split e and f at x^{2m − DEG(e)} instead of x^{⌊m/2⌋}; reason: the printed theorem is false: for a_0 = x^8, a_1 = x^7 + 1 over ℚ (remainders x^7 + 1, −x, 1) the printed HGCD returns R_{0,2} = [1 −x; x^6 1 − x^7] while R_{0,l(4)} = R_{0,1} = [0 1; 1 −x] (checked by #eval in Lean and in Python); it also fails on normal remainder sequences (a_0 = x^6 − x^5 − x^3 − x − 1, a_1 = x^5 + x^4 − x^3 − x^2 + x over ℚ returns R_{0,3} for R_{0,2}), and line 6 divides by e = 0 for a_0 = x^7, a_1 = x^6. The proof (p. 306) needs S at line 9 to be R^{(e,f)}_{0,l(m)}, which Lemma 8.7 gives only for the split k' = 2m − DEG(e); the corrected procedure agrees with R_{0,l(n/2)} on all 765,477 pairs over GF(2) (n ≤ 9) and GF(3) (n ≤ 5) and on 21,500 random pairs; the repair is that of Thull & Yap (1990). No input is excluded
--   - encoding: n = DEG(a_0) any natural number → 0 < n; reason: l(n/2) requires DEG(a_0) > n/2, which fails only at n = 0 (then a_1 = 0 and no index has degree > 0)
--   - encoding: l(n/2) with n/2 real → ell a₀ a₁ (n / 2) with ℕ division; reason: degrees are integers, so DEG ≤ n/2 iff DEG ≤ ⌊n/2⌋
--   - encoding: HGCD(a_0, a_1) = R_{0,l(n/2)} → HGCDCorrected a₀ a₁ R_{0,l(n/2)} ∧ every M with HGCDCorrected a₀ a₁ M equals R_{0,l(n/2)}; reason: the procedure is an inductive relation (call terminates with output M); the statement asserts termination and the value
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 8.17, p. 306

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
import Definitions.hex_b2.hex_4c.Def_AHU_Arith_Rmat
import Definitions.hex_25.hex_ca.Def_AHU_Arith_ell
import Definitions.hex_23.hex_ef.Def_AHU_Arith_HGCDCorrected

open Polynomial

namespace AHU.Arith

/-- Theorem 8.17 (p. 306), Aho, Hopcroft & Ullman (1974), corrected: let `a₀, a₁` be polynomials
over a field with `DEG(a₀) = n ≥ 1` and `DEG(a₁) < n`.  Then the half-GCD procedure of Fig. 8.7,
with the corrections of `HGCDCorrected` (an early return when `DEG(e) ≤ DEG(a₀)/2` after line 5,
and lines 7–8 splitting at `x^{2m − DEG(e)}`), terminates on `(a₀, a₁)` and returns exactly
`R_{0, l(n/2)}` of the remainder sequence of `(a₀, a₁)`.  (As printed, with Fig. 8.7 unchanged,
the theorem fails for `a₀ = x⁸`, `a₁ = x⁷ + 1` over `ℚ`.) -/
theorem theorem_8_17 {K : Type*} [Field K] (a₀ a₁ : K[X]) (n : ℕ)
    (hn : a₀.degree = n) (h₁ : a₁.degree < n) (hn₀ : 0 < n) :
    HGCDCorrected a₀ a₁ (Rmat a₀ a₁ 0 (ell a₀ a₁ (n / 2))) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) K[X], HGCDCorrected a₀ a₁ M →
        M = Rmat a₀ a₁ 0 (ell a₀ a₁ (n / 2)) := by sorry

end AHU.Arith
