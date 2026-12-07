-- Prove2me | Theorems.hex_6b.hex_91.Thm_CityAIROM_ow_ai
-- name    : CityAIROM.ow_ai
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:36.931103+00:00
-- url     : https://prove2.me/theorems/6b9151ff-1aef-5347-ad73-d2fde3f4029d
-- title:
--   One-wayness of a random oracle against preprocessing
-- statement:
--   Let $H:X\to Y$ be uniformly random, $N=|X|$, $M=|Y|$. Let $\mathrm{adv}:(X\to Y)\to[2^S]$ be any advice function and let $A(s,y)$ make at most $T$ queries. For uniform $x\in X$ and every $g\in\mathbb N$,
--   $$\Pr_{H,x}\big[H(A(\mathrm{adv}(H),H(x))^H)=H(x)\big]\le 2\big((S+g)(T+2)+T+1\big)\Big(\frac1N+\frac1M\Big)+2^{-g}.$$
-- source:
--   S. Coretti, Y. Dodis, S. Guo, J. Steinberger, Random oracles and non-uniformity, EUROCRYPT 2018, https://eprint.iacr.org/2017/937 (one-way functions in the AI-ROM); cf. Y. Dodis, S. Guo, J. Katz, Fixing cracks in the concrete: random oracles with auxiliary input, revisited, EUROCRYPT 2017, https://doi.org/10.1007/978-3-319-56614-6_16; A. De, L. Trevisan, M. Tulsiani, Time space tradeoffs for attacks against one-way functions and PRGs, CRYPTO 2010, https://eccc.weizmann.ac.il/report/2009/113/. Explicit constants: presampling with $T_{\mathrm{comb}}=T+2$, $P=(S+g)(T+2)$, composed with the BF-ROM bound.

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

namespace CityAIROM

/-- **One-wayness of a random oracle against preprocessing (CDGS18; cf. DGK17, DTT10).**
For every `S`-bit advice function `adv` of the oracle, every inverter `A` that on advice `s`
and image `y` makes at most `T` queries, and every `g`, the probability over a uniformly
random `H : X → Y` and a uniform `x` that `A (adv H)` on `H x` outputs a preimage of `H x` is
at most `2 ((S + g)(T + 2) + T + 1)(1/N + 1/M) + 2^{-g}`, where `N = |X|`, `M = |Y|`. -/
theorem ow_ai {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {S T : ℕ} (A : Fin (2 ^ S) → Y → OComp X Y X) (hA : ∀ s y, (A s y).QueryBounded T)
    (adv : (X → Y) → Fin (2 ^ S)) (g : ℕ) :
    prob (fun p : (X → Y) × X => (owGame (A (adv p.1)) p.2).eval p.1 = true) ≤
      2 * (((S + g) * (T + 2) + T + 1 : ℕ) : ℝ) *
          (1 / (Fintype.card X : ℝ) + 1 / (Fintype.card Y : ℝ)) + 1 / 2 ^ g := by sorry

end CityAIROM
