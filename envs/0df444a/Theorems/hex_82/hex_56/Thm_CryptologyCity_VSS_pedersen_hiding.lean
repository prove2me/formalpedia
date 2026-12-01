-- Prove2me | Theorems.hex_82.hex_56.Thm_CryptologyCity_VSS_pedersen_hiding
-- name    : CryptologyCity.VSS.pedersen_hiding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:18:56.178828+00:00
-- url     : https://prove2.me/theorems/8256d938-7353-5e7f-8272-f0af21b684c4
-- title:
--   Pedersen VSS is perfectly hiding
-- statement:
--   Let $G=\langle g\rangle$ have prime order $p$, $h\ne1$, and let the points $\alpha_i$ be distinct and nonzero. For every coalition $T$ with $|T|\le t$ and all $s_0,s_1\in\mathbb Z_p$, the law of (all $t+1$ Pedersen VSS commitments, the shares $(f(\alpha_i),f'(\alpha_i))_{i\in T}$) under uniform dealer coins is the same for the secret $s_0$ as for $s_1$.

import Definitions.hex_e5.hex_71.Def_CityVSS

open scoped ENNReal

namespace CryptologyCity.VSS

theorem pedersen_hiding {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (g h : G)
    (hg : IsCyclicGroupOfOrder g p) (hh : h ≠ 1) {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n)) (hT : T.card ≤ t)
    (s₀ s₁ : ZMod p) :
    (pedersenVSSView g h α T s₀ : PMF ((Fin (t + 1) → G) × (T → ZMod p × ZMod p))) =
      pedersenVSSView g h α T s₁ := by sorry

end CryptologyCity.VSS
