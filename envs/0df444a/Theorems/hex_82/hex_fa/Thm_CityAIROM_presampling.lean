-- Prove2me | Theorems.hex_82.hex_fa.Thm_CityAIROM_presampling
-- name    : CityAIROM.presampling
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:47.104643+00:00
-- url     : https://prove2.me/theorems/82fa5d03-dbeb-5cea-82d7-e761a238a8c4
-- title:
--   Multiplicative presampling: AI-ROM to bit-fixing ROM for unpredictability games
-- statement:
--   Let $X,Y,\Omega$ be finite, $N=|X|$, $M=|Y|$. Let $G(s,\omega)$, for $s\in[2^S]$ and $\omega\in\Omega$, be Boolean query trees with oracle access to $H:X\to Y$, each making at most $T$ queries for every oracle (the combined query complexity of challenger, adversary and verifier). Let $\mathrm{adv}:(X\to Y)\to[2^S]$ be an arbitrary advice function, and let $P,g\in\mathbb N$ with $(S+g)\,T\le P$. Suppose that for every $s$ and every partial assignment $f$ fixing at most $P$ points,
--   $$\Pr_{H\sim f,\ \omega}\big[G(s,\omega)^H=1\big]\le\varepsilon,$$
--   where $H$ is uniform among the functions consistent with $f$ (the $P$-bit-fixing random oracle). Then, for a uniformly random $H:X\to Y$ and uniform $\omega$,
--   $$\Pr_{H,\omega}\big[G(\mathrm{adv}(H),\omega)^H=1\big]\le 2\varepsilon+2^{-g}.$$
-- source:
--   S. Coretti, Y. Dodis, S. Guo, J. Steinberger, Random oracles and non-uniformity, EUROCRYPT 2018, https://eprint.iacr.org/2017/937 (multiplicative presampling theorem for unpredictability applications: $P\ge(S+\log\gamma^{-1})T_{\mathrm{comb}}$ gives $\varepsilon_{\mathrm{AI}}\le 2\varepsilon_{\mathrm{BF}}+\gamma$; here $\gamma=2^{-g}$). Theorem number not re-checked against the PDF.

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

namespace CityAIROM

/-- **Presampling, multiplicative form (Coretti–Dodis–Guo–Steinberger, EUROCRYPT 2018).**
Let `G s ω` be an unpredictability game played with advice `s` and game coins `ω`, given as a
query tree with combined (challenger + adversary + verifier) query complexity at most `T`.
Let `adv` be any `S`-bit advice function of the oracle. If `(S + g) · T ≤ P` and, for every
advice value `s` and every partial assignment `f` fixing at most `P` points, the game is won
with probability at most `ε` in the `P`-bit-fixing random-oracle model, then the game with
advice `adv H` is won with probability at most `2 ε + 2^{-g}` over a uniformly random oracle
`H : X → Y` and uniform coins `ω`. -/
theorem presampling {X Y Ω : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Ω] {S T P g : ℕ} (G : Fin (2 ^ S) → Ω → OComp X Y Bool)
    (hG : ∀ s ω, (G s ω).QueryBounded T) (adv : (X → Y) → Fin (2 ^ S))
    (hP : (S + g) * T ≤ P) (ε : ℝ)
    (hε : ∀ (s : Fin (2 ^ S)) (f : X → Option Y), fixedCard f ≤ P →
      probBF f (fun H ω => (G s ω).eval H = true) ≤ ε) :
    prob (fun p : (X → Y) × Ω => (G (adv p.1) p.2).eval p.1 = true) ≤
      2 * ε + 1 / 2 ^ g := by sorry

end CityAIROM
