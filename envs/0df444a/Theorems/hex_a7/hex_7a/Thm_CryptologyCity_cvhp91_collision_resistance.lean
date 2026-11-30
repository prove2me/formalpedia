-- Prove2me | Theorems.hex_a7.hex_7a.Thm_CryptologyCity_cvhp91_collision_resistance
-- name    : CryptologyCity.cvhp91_collision_resistance
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T20:37:11.546377+00:00
-- url     : https://prove2.me/theorems/a77ae9ad-eb48-55d7-a7dd-a92f925eb503
-- title:
--   CvHP91 hash $g^{x_1}h^{x_2}$: $\mathrm{Adv}^{\mathrm{cr}}_{\mathcal A} \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}$
-- statement:
--   Let $p$ be prime and let $g$ generate a finite group $G$ of order $p$. For every collision finder $\mathcal A$ against $H_{g,h}(x_1, x_2) = g^{x_1} h^{x_2}$ with key $h$ uniform in $G \setminus \{1\}$, define the DLOG adversary $\mathcal B(X)$. It outputs $0$ if $X = 1$, and otherwise runs $\mathcal A(X)$ and outputs $(x_1 - x_1')(x_2' - x_2)^{-1}$, computed from $\mathcal A$'s output $((x_1, x_2), (x_1', x_2'))$. Then
--   $$\mathrm{Adv}^{\mathrm{cr}}_{\mathcal A} \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}.$$
-- source:
--   Cryptology City, DLOG ⇒ CRHF, https://cryptology.city/Reductions/dlog-to-crhf-cvhp91 (Statement and Sketch). Chaum–van Heijst–Pfitzmann, CRYPTO 1991, https://doi.org/10.1007/3-540-46766-1_38. The fixed generator g is the DLOG base; for every g the bound holds, hence also for uniform g.

import Definitions.hex_a1.hex_be.Def_CryptologyCity_DLogCommitments
open scoped ENNReal

namespace CryptologyCity

theorem cvhp91_collision_resistance {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G)
    (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (A : CvHPAdversary G p) :
    cvhpCollisionAdv g p A ≤
      dlogAdv g p (fun X => if X = 1 then PMF.pure 0 else
        (A X).map fun out => (out.1.1 - out.2.1) * (out.2.2 - out.1.2)⁻¹) := by sorry

end CryptologyCity
