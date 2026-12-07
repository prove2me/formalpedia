-- Prove2me | Theorems.hex_be.hex_9c.Thm_CityHBS2_hors
-- name    : CityHBS2.hors
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:04.298482+00:00
-- url     : https://prove2.me/theorems/be9cead3-ed46-5195-8809-bd9f0eaf0d2e
-- title:
--   HORS few-time signatures
-- statement:
--   Let $f : X\to Y$ with $X$ finite and nonempty, $t\ge 1$, and $H : M \to [t]^k$ a message hash. In HORS the secret key is $sk\in X^t$, the public key is $(f(sk_i))_i$, and a signature on $m$ reveals $(sk_{H(m)_j})_{j\le k}$. For every adaptive $r$-time forger $\mathcal{A}$,
--
--   $$\mathrm{Adv}^{\mathrm{hors}}(\mathcal{A}) \le t\cdot \mathrm{Adv}^{\mathrm{inv}}_f(\mathcal{R}_{\mathcal{A}}) + \mathrm{Adv}^{\mathrm{sr}}(\mathcal{S}_{\mathcal{A}}),$$
--
--   where $\mathcal{R}_{\mathcal{A}}$ (`horsRed`) plants the challenge at a guessed index, and $\mathcal{S}_{\mathcal{A}}$ (`srRed`) runs the game honestly and outputs the queried messages and the forged message; its advantage is the probability that the forged message is fresh and $H$ of it is covered by the indices of the queried messages (a break of subset resilience). This is the security theorem of Reyzin and Reyzin (ACISP 2002) in Rogaway's human-ignorance style for the fixed hash $H$.
-- source:
--   https://eprint.iacr.org/2002/014

import Definitions.hex_58.hex_65.Def_CityHBS2
import Mathlib

open CityHBS

namespace CityHBS2

theorem hors {X Y M : Type} [Fintype X] [Nonempty X] {t k : ℕ} [NeZero t] (f : X → Y)
    (H : M → Fin k → Fin t) (A : HORSForger X Y M t k) :
    advHORS f H A ≤ t * advInv f (horsRed f H A) + advSR f H A := by sorry

end CityHBS2
