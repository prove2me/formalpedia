-- Prove2me | Theorems.hex_cc.hex_09.Thm_CityAIROM_cr_salted
-- name    : CityAIROM.cr_salted
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:42.797485+00:00
-- url     : https://prove2.me/theorems/cc0955ad-3214-5d66-bb55-d8d6680550f0
-- title:
--   Salting defeats preprocessing for collision resistance
-- statement:
--   Let $K,X,Y$ be finite and $H:K\times X\to Y$ a uniformly random function. Let $\mathrm{adv}:(K\times X\to Y)\to[2^S]$ be any $S$-bit advice function of the oracle, and let $A(s,a)$ be an online algorithm that, on advice $s$ and salt $a$, makes at most $T$ queries to $H$ and outputs a pair $(x,x')$. For a uniform salt $a\in K$ and every $g\in\mathbb N$,
--   $$\Pr_{H,a}\big[x\ne x'\ \wedge\ H(a,x)=H(a,x')\ \text{ where }(x,x')=A(\mathrm{adv}(H),a)^H\big]\le\frac{2(S+g)(T+2)}{|K|}+\frac{(T+2)(T+1)}{|Y|}+2^{-g}.$$
-- source:
--   S. Coretti, Y. Dodis, S. Guo, J. Steinberger, Random oracles and non-uniformity, EUROCRYPT 2018, https://eprint.iacr.org/2017/937 (salted collision resistance in the AI-ROM, $O(ST/K+T^2/M)$); cf. Y. Dodis, S. Guo, J. Katz, Fixing cracks in the concrete: random oracles with auxiliary input, revisited, EUROCRYPT 2017, https://doi.org/10.1007/978-3-319-56614-6_16. Explicit constants are ours: presampling with $T_{\mathrm{comb}}=T+2$, $P=(S+g)(T+2)$, composed with the BF-ROM bound.

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

namespace CityAIROM

/-- **Salting defeats preprocessing for collision resistance (CDGS18; cf. DGK17).** For
`H : K × X → Y`, every `S`-bit advice function `adv` of the oracle, every online adversary
`A` that on advice `s` and salt `a` makes at most `T` queries, and every `g`, the probability
over a uniformly random `H` and a uniform salt `a` that `A (adv H) a` outputs `x ≠ x'` with
`H (a, x) = H (a, x')` is at most `2 (S + g)(T + 2)/K + (T + 2)(T + 1)/M + 2^{-g}`. -/
theorem cr_salted {K X Y : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {S T : ℕ} (A : Fin (2 ^ S) → K → OComp (K × X) Y (X × X))
    (hA : ∀ s a, (A s a).QueryBounded T) (adv : (K × X → Y) → Fin (2 ^ S)) (g : ℕ) :
    prob (fun p : (K × X → Y) × K => (crGame (A (adv p.1)) p.2).eval p.1 = true) ≤
      2 * (((S + g) * (T + 2) : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((T + 2) * (T + 1) : ℕ) / (Fintype.card Y : ℝ) + 1 / 2 ^ g := by sorry

end CityAIROM
