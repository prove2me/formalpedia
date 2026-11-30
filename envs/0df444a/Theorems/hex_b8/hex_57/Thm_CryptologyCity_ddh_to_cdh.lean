-- Prove2me | Theorems.hex_b8.hex_57.Thm_CryptologyCity_ddh_to_cdh
-- name    : CryptologyCity.ddh_to_cdh
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T00:40:25.773691+00:00
-- url     : https://prove2.me/theorems/b85705f5-4ec3-4475-98ec-040c7793b928
-- title:
--   DDH ⇒ CDH: $\mathrm{Adv}^{\mathrm{ddh}}_{\mathcal B} \ge \mathrm{Adv}^{\mathrm{cdh}}_{\mathcal A} - 1/p$
-- statement:
--   Let $g$ generate a group $G$ of order $p$. For every CDH adversary $\mathcal A$, define the DDH adversary $\mathcal B(X, Y, Z)$: run $\mathcal A(X, Y)$ and output $0$ ("real") if its answer equals $Z$, and $1$ ("random") otherwise. Then
--   $$\mathrm{Adv}^{\mathrm{ddh}}_{\mathcal B} \;\ge\; \mathrm{Adv}^{\mathrm{cdh}}_{\mathcal A} - \frac1p,$$
--   where $\mathrm{Adv}^{\mathrm{ddh}} = |2\Pr[\text{win}] - 1|$ and $\mathrm{Adv}^{\mathrm{cdh}}$ is the probability of outputting $g^{xy}$.
-- source:
--   Cryptology City, DDH ⇒ CDH, https://cryptology.city/Reductions/ddh-to-cdh (Statement; folklore), per group: the wiki's additive loss E[1/p] is 1/p for a fixed group of order p. Games: https://cryptology.city/Assumptions/decisional-diffie-hellman and https://cryptology.city/Assumptions/computational-diffie-hellman (Assumption sections).

import Definitions.hex_07.hex_cb.Def_CryptologyCity_DLogGames
open scoped ENNReal

namespace CryptologyCity

theorem ddh_to_cdh {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (A : CDHAdversary G) :
    (cdhAdv g p A).toReal - 1 / (p : ℝ) ≤
      ddhAdv g p (fun X Y Z => (A X Y).map fun Z' => decide (Z' ≠ Z)) := by sorry

end CryptologyCity
