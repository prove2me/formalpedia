-- Prove2me | Theorems.hex_8d.hex_7d.Thm_CryptologyCity_schnorr_reset
-- name    : CryptologyCity.schnorr_reset
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T21:56:52.78357+00:00
-- url     : https://prove2.me/theorems/8d7d854d-8d83-48c2-8d7e-eed7697179ee
-- title:
--   Reset Lemma for Schnorr, sharp form: $\varepsilon^2 - \varepsilon/|C| \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}$
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. Let $C \subseteq \mathbb Z_p$ be nonempty. For every passive impersonator $\mathcal A$, with $\varepsilon = \mathrm{Adv}^{\mathrm{imp\text{-}pa}}_{\mathcal A}$ and $\mathcal B$ = `schnorrRewind`,
--   $$\varepsilon^2 - \frac{\varepsilon}{|C|} \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}.$$
-- source:
--   Reset Lemma, Bellare–Palacio, CRYPTO 2002, https://doi.org/10.1007/3-540-45708-9_11 (the proof gives acc ≥ ε² − ε/|C|, which is at least (ε − 1/|C|)² when ε ≥ 1/|C|). Cryptology City, DLOG ⇒ Schnorr identification, https://cryptology.city/Reductions/dlog-to-schnorr-signatures-sch91.

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification
open scoped ENNReal

namespace CryptologyCity

theorem schnorr_reset {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    {St : Type*} (A : SchnorrPassiveImpersonator G p St) :
    (schnorrPassiveAdv g p C hC A).toReal ^ 2 - (schnorrPassiveAdv g p C hC A).toReal / C.card ≤
      (dlogAdv g p (schnorrRewind g p C hC A)).toReal := by sorry

end CryptologyCity
