-- Prove2me | Theorems.hex_99.hex_18.Thm_CityOT_beaver_correct
-- name    : CityOT.beaver_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:02.428084+00:00
-- url     : https://prove2.me/theorems/991862e0-8f30-5434-99b0-83c4e08009c9
-- title:
--   Beaver OT precomputation is correct
-- statement:
--   Let $M$ be an abelian group. A precomputed random OT gives the sender $(r_0,r_1)\in M^2$ and the receiver a bit $c$ and $r_c$. Online, the receiver with choice $\sigma$ sends $e=\sigma\oplus c$; the sender with $(m_0,m_1)$ sends $z_j=m_j+r_{j\oplus e}$; the receiver outputs $z_\sigma-r_c$.
--
--   For all $\sigma,c,(m_0,m_1),(r_0,r_1)$ the receiver outputs $m_\sigma$.
-- source:
--   Beaver, Precomputing Oblivious Transfer, CRYPTO 1995, https://doi.org/10.1007/3-540-44750-4_8

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **Beaver precomputation: correctness.** For every group `M`, choice `σ`, random-OT
outputs `c` and `(r₀, r₁)`, and messages `(m₀, m₁)`, the receiver outputs `m_σ`. -/
theorem beaver_correct {M : Type} [AddCommGroup M] (σ c : Bool) (m r : M × M) :
    beaverOut σ c m r = pick m σ := by sorry

end CityOT
