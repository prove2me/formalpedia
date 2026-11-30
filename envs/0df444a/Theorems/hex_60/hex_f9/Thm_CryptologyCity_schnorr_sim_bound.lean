-- Prove2me | Theorems.hex_60.hex_f9.Thm_CryptologyCity_schnorr_sim_bound
-- name    : CryptologyCity.schnorr_sim_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T23:22:40.021177+00:00
-- url     : https://prove2.me/theorems/60f917de-51ec-5fd6-8915-5ed737628c52
-- title:
--   Schnorr signing simulation: $\varepsilon \le \Pr[\text{simulated forgery}] + q_S(q_H+q_S)/p$
-- statement:
--   Let $g$ generate a group $G$ of order $p \ge 1$, let $M$ have decidable equality and let $C \subseteq \mathbb Z_p$ be nonempty. For every forger $\mathcal A$ whose programs all make at most $q_H$ hash and $q_S$ signing queries on every branch,
--   $$\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathcal A} \le \Pr\left[\texttt{schnorrSimForge}(g^x, P, \sigma, h) \ne \bot\right] + \frac{q_S(q_H + q_S)}{p},$$
--   where $x \leftarrow \mathbb Z_p$, $P \leftarrow \mathcal A(g^x)$, $\sigma \leftarrow (C \times \mathbb Z_p)^{q_S}$ and $h \leftarrow C^{q_H + 1}$.
-- source:
--   Cryptology City, DLOG ⇒ Schnorr signatures, https://cryptology.city/Reductions/dlog-and-rom-to-schnorr-signatures-sch91 (Sketch: signing queries are answered with the HVZK simulator by programming H). Pointcheval–Stern, EUROCRYPT 1996, https://doi.org/10.1007/3-540-68339-9_33; Pointcheval–Stern, J. Cryptology 2000, https://doi.org/10.1007/s001450010003.

import Definitions.hex_4e.hex_fe.Def_CryptologyCity_SchnorrROM
open scoped ENNReal

namespace CryptologyCity

theorem schnorr_sim_bound {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M]
    (g : G) (p : ℕ) [NeZero p] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : SchnorrForger G M p)
    (hA : ∀ X, ∀ P ∈ (A X).support, P.Within qH qS) :
    schnorrEUFAdv g p C hC A ≤
      ((PMF.uniformOfFintype (ZMod p)).bind fun x => (A (g ^ x.val)).bind fun P =>
        (iidPMF (schnorrSignCoin C hC) qS).bind fun σ =>
          (iidPMF (PMF.uniformOfFinset C hC) (qH + 1)).map fun h =>
            (schnorrSimForge g (g ^ x.val) P (List.ofFn σ) (List.ofFn h)).isSome) true +
        (qS * (qH + qS) : ℝ≥0∞) / p := by sorry

end CryptologyCity
