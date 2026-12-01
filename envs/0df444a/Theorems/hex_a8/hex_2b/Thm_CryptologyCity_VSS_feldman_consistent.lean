-- Prove2me | Theorems.hex_a8.hex_2b.Thm_CryptologyCity_VSS_feldman_consistent
-- name    : CryptologyCity.VSS.feldman_consistent
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:18:56.207978+00:00
-- url     : https://prove2.me/theorems/a82bcbe3-32c9-56ca-8102-e6842ce3c2ce
-- title:
--   Feldman VSS is consistent
-- statement:
--   Let $G=\langle g\rangle$ have prime order $p$ and the points $\alpha_i$ be distinct. For any commitments $C\in G^{t+1}$, any shares $\sigma\in\mathbb Z_p^n$ and any sets $S,S'$ of exactly $t+1$ parties such that every $\sigma_i$ with $i\in S\cup S'$ passes Feldman's check at $\alpha_i$,
--   $$\mathrm{rec}_S(\sigma)=\mathrm{rec}_{S'}(\sigma)\quad\text{and}\quad g^{\mathrm{rec}_S(\sigma)}=C_0.$$

import Definitions.hex_e5.hex_71.Def_CityVSS

open scoped ENNReal

namespace CryptologyCity.VSS

theorem feldman_consistent {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (g : G)
    (hg : IsCyclicGroupOfOrder g p) {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (C : Fin (t + 1) → G) (σ : Fin n → ZMod p)
    (S S' : Finset (Fin n)) (hS : S.card = t + 1) (hS' : S'.card = t + 1)
    (hv : ∀ i ∈ S ∪ S', feldmanCheck g C (α i) (σ i)) :
    reconOn α S σ = reconOn α S' σ ∧ g ^ (reconOn α S σ).val = C 0 := by sorry

end CryptologyCity.VSS
