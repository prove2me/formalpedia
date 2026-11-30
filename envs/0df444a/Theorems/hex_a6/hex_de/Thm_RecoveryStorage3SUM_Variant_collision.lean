-- Prove2me | Theorems.hex_a6.hex_de.Thm_RecoveryStorage3SUM_Variant_collision
-- name    : RecoveryStorage3SUM.Variant.collision
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:47.19822+00:00
-- url     : https://prove2.me/theorems/a6deaf4a-799a-46b3-b7b3-6c9987a2f161
-- title:
--   Collisions of the padded self-map
-- statement:
--   Let $X\subseteq A$ be a part, $p\ge1$, and $G:[2p]\to[2p]$ the padded map of $X$ (unmarked pairs of $X\times B$ go to their residue mod $p$, everything else to $p+(x\bmod p)$). Then the number of colliding ordered pairs satisfies
--
--   $$\bigl|\{(x,x')\in[2p]^2: G(x)=G(x')\}\bigr|\le\sum_{r<p}d_r^2+4p,$$
--
--   where $d_r=|M_r\cap(X\times B)|$ is the load of residue $r$.
--
--   This bounds the collision probability $q(G)$ that enters the space bound of Lemma 2.3 by the loads controlled by the load check.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §4.1, proof of Lemma 4.4 / space bound, pp.10–11

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[pure, combinatorics]** Collisions of the padded map: `(2p)² q(G) ≤ ∑_r d_r² + 4p`. -/
theorem collision (X B R : Finset ℤ) (p : ℕ) :
    ((Finset.range (2 * p) ×ˢ Finset.range (2 * p)).filter
        fun x => paddedMap X B R p x.1 = paddedMap X B R p x.2).card ≤
      ∑ r ∈ Finset.range p, (unmarkedClass X B R p r).card ^ 2 + 4 * p := by sorry

end RecoveryStorage3SUM.Variant
