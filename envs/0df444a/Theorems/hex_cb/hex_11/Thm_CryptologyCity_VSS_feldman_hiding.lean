-- Prove2me | Theorems.hex_cb.hex_11.Thm_CryptologyCity_VSS_feldman_hiding
-- name    : CryptologyCity.VSS.feldman_hiding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:18:56.183711+00:00
-- url     : https://prove2.me/theorems/cb115cfb-6a74-5fdf-aa5b-4e92d1aa0caf
-- title:
--   Feldman VSS reveals nothing beyond $g^s$
-- statement:
--   Let $G=\langle g\rangle$ have prime order $p$, let the points $\alpha_i$ be distinct and nonzero, and let $T$ be a coalition of exactly $t$ parties. For every adversary $A$ that receives the Feldman commitments and $T$'s shares of a uniformly random secret and outputs a guess, the secret-recovery game of $A$ is equal, as a distribution on $\{\mathrm{true},\mathrm{false}\}$, to the DLOG game of the explicit adversary `feldmanToDLog`$(A)$, which on input $X$ draws uniform shares $u$ for $T$ and runs $A$ on `feldmanSim`$(X,u)$ and $u$. In particular the recovery probability equals $\mathrm{Adv}^{\mathrm{dl}}(\texttt{feldmanToDLog}(A))$.

import Definitions.hex_e5.hex_71.Def_CityVSS

open scoped ENNReal

namespace CryptologyCity.VSS

theorem feldman_hiding {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (g : G)
    (hg : IsCyclicGroupOfOrder g p) {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n)) (hT : T.card = t)
    (A : FeldmanAdversary G p t T) :
    feldmanRecoveryGame g α T A = dlogGame g p (feldmanToDLog g α T A) := by sorry

end CryptologyCity.VSS
