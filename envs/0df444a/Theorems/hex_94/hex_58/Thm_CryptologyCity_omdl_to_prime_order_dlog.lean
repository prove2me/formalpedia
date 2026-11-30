-- Prove2me | Theorems.hex_94.hex_58.Thm_CryptologyCity_omdl_to_prime_order_dlog
-- name    : CryptologyCity.omdl_to_prime_order_dlog
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T00:59:34.777602+00:00
-- url     : https://prove2.me/theorems/9458d3da-b71f-4fb0-96a4-89904f23ab6a
-- title:
--   OMDL ⇒ prime-order DLOG, with equal advantage
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. For every $\ell \ge 0$ and every DLOG adversary $\mathcal A$, the OMDL adversary `omdlOfDLog ℓ A` works as follows. It queries the discrete-logarithm oracle on the first $\ell$ challenges $X_0, \dots, X_{\ell-1}$, runs $\mathcal A$ on the last challenge $X_\ell$, and outputs the $\ell$ oracle answers followed by $\mathcal A$'s output. Its advantage in the OMDL game with $\ell$ queries equals the DLOG advantage of $\mathcal A$:
--   $$\mathrm{Adv}^{\mathrm{om\text{-}dl}}_{\mathcal B,\ell} = \mathrm{Adv}^{\mathrm{dl}}_{\mathcal A}.$$
-- source:
--   Cryptology City, OMDL ⇒ Prime-order DLOG, https://cryptology.city/Reductions/omdl-to-prime-order-dlog (Statement and Sketch; folklore). OMDL game: https://cryptology.city/Assumptions/discrete-logarithm#one-more-discrete-logarithm.

import Definitions.hex_07.hex_cb.Def_CryptologyCity_DLogGames
open scoped ENNReal

namespace CryptologyCity

theorem omdl_to_prime_order_dlog {G : Type*} [Group G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (ℓ : ℕ) (A : DLogAdversary G p) :
    omdlAdv g p ℓ (omdlOfDLog ℓ A) = dlogAdv g p A := by sorry

end CryptologyCity
