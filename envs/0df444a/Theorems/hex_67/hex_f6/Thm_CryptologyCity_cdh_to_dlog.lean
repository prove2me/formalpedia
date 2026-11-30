-- Prove2me | Theorems.hex_67.hex_f6.Thm_CryptologyCity_cdh_to_dlog
-- name    : CryptologyCity.cdh_to_dlog
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T00:49:58.293813+00:00
-- url     : https://prove2.me/theorems/67f60c5b-8624-4006-8c3f-45015894dc41
-- title:
--   CDH ⇒ DLOG: $\mathrm{Adv}^{\mathrm{cdh}}_{\mathcal B} \ge \mathrm{Adv}^{\mathrm{dl}}_{\mathcal A}$
-- statement:
--   Let $g$ generate a group $G$ of order $p$. For every DLOG adversary $\mathcal A$, define the CDH adversary $\mathcal B(X, Y)$: run $\mathcal A(X)$ to obtain $\hat x$ and output $Y^{\hat x}$. Then
--   $$\mathrm{Adv}^{\mathrm{cdh}}_{\mathcal B} \;\ge\; \mathrm{Adv}^{\mathrm{dl}}_{\mathcal A}.$$
-- source:
--   Cryptology City, CDH ⇒ DLOG, https://cryptology.city/Reductions/cdh-to-dlog (Statement and Sketch; folklore). Game: https://cryptology.city/Assumptions/discrete-logarithm (Assumption).

import Definitions.hex_07.hex_cb.Def_CryptologyCity_DLogGames
open scoped ENNReal

namespace CryptologyCity

theorem cdh_to_dlog {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (A : DLogAdversary G p) :
    dlogAdv g p A ≤ cdhAdv g p (fun X Y => (A X).map fun x' => Y ^ x'.val) := by sorry

end CryptologyCity
