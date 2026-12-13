-- Prove2me | Theorems.hex_da.hex_97.Thm_EntanglementCost_explicit_preparation
-- name    : EntanglementCost.explicit_preparation
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-13T17:50:24.069664+00:00
-- url     : https://prove2.me/theorems/da976c7e-e47d-53e3-9faa-027a75c53393
-- title:
--   Explicit joint preparation saves a linear number of Bell pairs
-- statement:
--   Fix a prime $p$ with $\ln p\ge336$. For all sufficiently large $H$, put $m=2H$. The ordered Weyl catalogue specifies normalized projections $\rho,\sigma$ of rank $p^H$. The product of their total dimensions is $((2p(p-1))^2\lfloor\sqrt p\rfloor)^m$. Writing $\tau=\rho\otimes\sigma$, one has
--   $$E_C(\tau)\le E_F(\tau)\le E_C^{(1),0}(\tau)\le E_C(\rho)+E_C(\sigma)-\frac{m}{2p}.$$
--   For the same pair, an integer offset computed from $p,m$ alone specifies which branch receives maximally entangled pairs. After adding local pure registers, reading a fair local flag increases the cost by at least $m/(4p)$ on both branches. The full flagged state has dimension at most $2^{KH}$ for some $K$ depending only on $p$.
--
--   The proof uses regularized entanglement of formation and the ceiling of the base-two logarithm of the Schmidt number. The operational interpretation of that ceiling as the cost of exact one-way preparation uses the Schmidt-number characterization.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorem 2, p. 3, equation (4), and Theorem 3, p. 3, integer Bell-pair alternative.

import Definitions.hex_92.hex_57.Def_ECPair
import Definitions.hex_94.hex_e5.Def_ECBell

open EntanglementCost Nonadditivity Entropy Channels DeterministicCatalogue Masks
open scoped Classical

theorem EntanglementCost.explicit_preparation (p : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    ∃ K H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      let pair := Catalogue.projections (odd_characteristic big) H
      let ρ := pair.1
      let σ := pair.2
      let τ := joint ρ.state σ.state
      IsFlat ρ.state (p^H) ∧ IsFlat σ.state (p^H) ∧
      ρ.dim * σ.dim = ((2*p*(p-1))^2 * Nat.sqrt p)^(2*H) ∧
      cost τ ≤ formation τ ∧ formation τ ≤ (oneShot τ:ℝ) ∧
      (oneShot τ:ℝ) ≤ cost ρ.state + cost σ.state - (2*(H:ℝ))/(2*p) ∧
      ∃ ω : BitState, BellPadding ρ σ (Offset.pairs p (2*H)) ω ∧
        ω.dim ≤ 2^(K*H) ∧
        (2*(H:ℝ))/(4*p) ≤ min (cost ω.left) (cost ω.right) - cost ω.input := by sorry
