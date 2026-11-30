-- Prove2me | Theorems.hex_73.hex_01.Thm_CryptologyCity_schnorr_passive_security
-- name    : CryptologyCity.schnorr_passive_security
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T21:50:29.420606+00:00
-- url     : https://prove2.me/theorems/73015a2a-8613-5846-b2c2-e7d878869842
-- title:
--   Schnorr identification, passive attack: $(\varepsilon - 1/|C|)^2 \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}$
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. Let $C \subseteq \mathbb Z_p$ be nonempty. For every passive impersonator $\mathcal A$ against the Schnorr protocol with challenge space $C$, let $\varepsilon = \mathrm{Adv}^{\mathrm{imp\text{-}pa}}_{\mathcal A}$ and let $\mathcal B$ be the rewinding reduction `schnorrRewind`. If $\varepsilon \ge 1/|C|$, then
--   $$\left(\varepsilon - \frac{1}{|C|}\right)^2 \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}.$$
-- source:
--   Cryptology City, DLOG ⇒ Schnorr identification, https://cryptology.city/Reductions/dlog-to-schnorr-signatures-sch91 (Notes: by the Reset Lemma, a passive impersonator with success probability ε ≥ 1/|C| yields a DLOG solver with success probability at least (ε − 1/|C|)²). Reset Lemma: Bellare–Palacio, CRYPTO 2002, https://doi.org/10.1007/3-540-45708-9_11. Protocol: Schnorr, J. Cryptology 1991, https://doi.org/10.1007/BF00196725. Passive game: https://cryptology.city/Primitives/identification-scheme#impersonation-under-passive-attack.

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification
open scoped ENNReal

namespace CryptologyCity

theorem schnorr_passive_security {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    {St : Type*} (A : SchnorrPassiveImpersonator G p St)
    (hε : 1 / (C.card : ℝ) ≤ (schnorrPassiveAdv g p C hC A).toReal) :
    ((schnorrPassiveAdv g p C hC A).toReal - 1 / C.card) ^ 2 ≤
      (dlogAdv g p (schnorrRewind g p C hC A)).toReal := by sorry

end CryptologyCity
