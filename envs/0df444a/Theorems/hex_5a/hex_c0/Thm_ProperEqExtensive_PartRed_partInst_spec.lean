-- Prove2me | Theorems.hex_5a.hex_c0.Thm_ProperEqExtensive_PartRed_partInst_spec
-- name    : ProperEqExtensive.PartRed.partInst_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:17:25.412496+00:00
-- url     : https://prove2.me/theorems/5ac09ef4-4e24-54a6-b404-bf2150629e61
-- title:
--   Theorem 3.3 (proof): player 2's deterministic play in the Partition game
-- statement:
--   Let $w \in \mathbb Z^d$ be a Partition instance and consider the two-player identical-interest polytope game of the proof of Theorem 3.3: player 1 plays in $X = \{(t,z) \in [0,1] \times \mathbb R^d : \|z\|_\infty \le 1 - t,\ \langle w, z\rangle \le 1 - t\}$, player 2 has pure strategies $0$ and $1$, and both receive
--
--   $$
--   u((t,z),y) = -\tfrac12 t + \langle w,z\rangle + \frac{y}{3(1+\|w\|_1)}\,(1 - \langle w,z\rangle - 2t).
--   $$
--
--   Then the instance is valid (a nonempty bounded polytope and a multilinear utility circuit), and:
--
--   1. if $w$ has a partition $z \in \{-1,1\}^d$ with $\langle w,z\rangle = 0$, player 2 plays $1$ in every normal-form proper equilibrium;
--   2. otherwise player 2 plays $0$ in every normal-form proper equilibrium.
--
--   In the flipped instance, where player 2's two pure strategies are exchanged ($y$ replaced by $1-y$ in the utility), the conclusions are exchanged.
--
--   This is the core of the NP- and coNP-hardness of Theorem 3.3: the bit that player 2 plays in every proper equilibrium decides Partition.
-- source:
--   arXiv:2602.10096v1, proof of Theorem 3.3 with Lemmas 3.5 and 3.6, p. 8-9 (PDF pp. 10-11)

import Mathlib
import Definitions.hex_2d.hex_b2.Def_ProperEqExtensive_PartRed

namespace ProperEqExtensive.PartRed

open ProperEqExtensive

/-- Theorem 3.3 (proof, p. 8): the explicit instance `partInst w flip` is valid, and player 2
plays deterministically in every normal-form proper equilibrium: with `flip = false` it plays `1`
if the Partition instance `w` is solvable and `0` otherwise (Lemmas 3.5 and 3.6 passed to the
limit); with `flip = true` (player 2's labels exchanged) the other way round. -/
theorem partInst_spec {d : ℕ} (w : Fin d → ℤ) :
    (HasPartition w → (partInst w false).P2AlwaysPlays 1 ∧ (partInst w true).P2AlwaysPlays 0) ∧
    (¬ HasPartition w → (partInst w false).P2AlwaysPlays 0 ∧ (partInst w true).P2AlwaysPlays 1) := by sorry

end ProperEqExtensive.PartRed
