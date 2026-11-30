-- Prove2me | Theorems.hex_a2.hex_11.Thm_CryptologyCity_schnorr_rom_security
-- name    : CryptologyCity.schnorr_rom_security
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T23:22:43.637135+00:00
-- url     : https://prove2.me/theorems/a2116c31-7349-5f74-89c9-f88fabe7590a
-- title:
--   Schnorr signatures, EUF-CMA in the ROM: $(\varepsilon - \delta)_+^2/(q_H+1) - 1/|C| \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}$
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. Let $M$ be a message type with decidable equality and let $C \subseteq \mathbb Z_p$ be nonempty. For every forger $\mathcal A$ whose programs all make at most $q_H$ hash and $q_S$ signing queries on every branch, let $\varepsilon = \mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathcal A}$, let $\delta = q_S(q_H + q_S)/p$, and let $\mathcal B$ be the forking reduction `schnorrFork`. Then
--   $$\frac{\left(\max(\varepsilon - \delta, 0)\right)^2}{q_H + 1} - \frac{1}{|C|} \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}.$$
-- source:
--   Cryptology City, DLOG ⇒ Schnorr signatures, https://cryptology.city/Reductions/dlog-and-rom-to-schnorr-signatures-sch91 (Statement: EUF-CMA in the ROM under DLOG; Sketch: HVZK signing simulation and forking). Exact bound from the general forking lemma: Bellare–Neven, ACM CCS 2006, Lemma 1, https://doi.org/10.1145/1180405.1180453, and Cryptology City, Forking lemma, https://cryptology.city/Folklore/forking-lemma (Application to Fiat–Shamir signatures: probability about ε²/q). Original proof: Pointcheval–Stern, EUROCRYPT 1996, https://doi.org/10.1007/3-540-68339-9_33; Pointcheval–Stern, J. Cryptology 2000, https://doi.org/10.1007/s001450010003.

import Definitions.hex_4e.hex_fe.Def_CryptologyCity_SchnorrROM
open scoped ENNReal

namespace CryptologyCity

theorem schnorr_rom_security {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M]
    (g : G) (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : SchnorrForger G M p)
    (hA : ∀ X, ∀ P ∈ (A X).support, P.Within qH qS) :
    ((schnorrEUFAdv g p C hC A - (qS * (qH + qS) : ℝ≥0∞) / p).toReal) ^ 2 / (qH + 1) -
        1 / C.card ≤
      (dlogAdv g p (schnorrFork g p C hC qH qS A)).toReal := by sorry

end CryptologyCity
