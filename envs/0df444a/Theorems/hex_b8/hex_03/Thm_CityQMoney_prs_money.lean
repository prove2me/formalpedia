-- Prove2me | Theorems.hex_b8.hex_03.Thm_CityQMoney_prs_money
-- name    : CityQMoney.prs_money
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:29:52.624034+00:00
-- url     : https://prove2.me/theorems/b80346f9-e044-576b-be15-651d30470b79
-- title:
--   Pseudorandom states give private-key quantum money (cryptographic no-cloning)
-- statement:
--   *(Ji–Liu–Song 2018.)* Let $d \ge 1$, let $G$ be a valid state generator with key space $K$ and output dimension $d$, and let $\Phi$ be a valid channel from $t$ copies to $t+1$ copies. Then:
--
--   1. $0 \le \operatorname{cloneTest}(\Phi) \le 1$;
--   2. for every valid ensemble $S$ on $\mathbb{C}^d$ that is both a $(t+1)$-design and a $(2t+1)$-design,
--
--   $$
--   \operatorname{moneyAdv}(G, \Phi) \le 2 \cdot \operatorname{prsAdv}\bigl(G,\ 2t+1,\ \operatorname{cloneTest}(\Phi)\bigr) + \frac{t+1}{d+t} .
--   $$
--
--   The inequality does not mention $S$. The ensemble stands in for integration over the Haar measure in the proof; one exists by Seymour–Zaslavsky, so the inequality holds for all $G$ and $\Phi$.
--
--   This is the concrete form of JLS18 Theorem 3 (cryptographic no-cloning, $m'=m+1$) with the swap-test distinguisher of its proof. It bounds the soundness error of the JLS money scheme against counterfeiters that output exactly $t+1$ registers, all of which must pass. JLS let the counterfeiter output $r\ge t+1$ registers and win when more than $t$ pass, and handle that case through no-cloning with a reflection oracle (their Theorem 6), which is not formalized here.
-- source:
--   Ji–Liu–Song, Pseudorandom Quantum States, CRYPTO 2018, https://eprint.iacr.org/2018/544, Theorem 3 (m' = m+1)

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS
import Definitions.hex_1b.hex_02.Def_CityQMoney

namespace CityQMoney

open scoped BigOperators Matrix ComplexOrder
open CityPRS

/-- **PRS ⇒ private-key quantum money: cryptographic no-cloning** (Ji–Liu–Song, CRYPTO 2018,
ePrint 2018/544, Theorem 3 with `m' = m + 1`, and the distinguisher of its proof). For a
valid state generator `G` with output dimension `d` and every counterfeiter `Φ` from `t`
banknotes to `t + 1` registers, the fixed reduction `cloneTest Φ` is an effect on `2t + 1`
copies and
`moneyAdv G Φ ≤ 2 · prsAdv G (2t+1) (cloneTest Φ) + (t+1)/(d+t)`.

The inequality is asserted under the hypothesis that some ensemble `S` is both a `(t+1)`-design
and a `(2t+1)`-design; its conclusion does not mention `S`. The ensemble is only a proof device
standing in for integration over the Haar measure, and one exists for all `d ≥ 1` and `t`
(Seymour–Zaslavsky, 1984), so the inequality holds unconditionally.

This bounds the soundness error of the JLS money scheme (their Definition 4, Theorem 7) against
counterfeiters that output exactly `t + 1` registers, all of which must pass. JLS let the
counterfeiter output `r ≥ t + 1` registers and win when more than `t` pass, and handle that case
through no-cloning with a reflection oracle (their Theorem 6), which is not formalized here. -/
theorem prs_money {K : Type} [Fintype K] {d t : ℕ} (hd : 0 < d) (G : StateGen K d)
    (hG : G.IsValid) (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (hΦ : Φ.IsValid) :
    IsEffect (cloneTest Φ) ∧
      ∀ S : Ensemble d, S.IsValid → S.IsDesign (t + 1) → S.IsDesign (2 * t + 1) →
        moneyAdv G Φ ≤ 2 * prsAdv G (2 * t + 1) (cloneTest Φ) + ((t : ℝ) + 1) / ((d : ℝ) + t) := by
  sorry

end CityQMoney
