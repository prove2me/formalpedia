-- Prove2me | Theorems.hex_d6.hex_e0.Thm_FourBlockIP350_Main_IDP_idpPeriod_spec
-- name    : FourBlockIP350.Main.IDP.idpPeriod_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:12:47.106945+00:00
-- url     : https://prove2.me/theorems/d6e0a814-1d1f-5ee0-b344-88bbf23437ae
-- title:
--   Explicit uniform $n$-fold IDP dilation (Proposition 2.6)
-- statement:
--   This is Proposition 2.6 (uniform $n$-fold IDP dilation) for the explicit factor $N(k,\bar\Delta)=$ `idpPeriod k Δ`.
--
--   There are absolute positive constants $C,c$ such that for all integers $k,\bar\Delta\ge1$:
--
--   1. $N(k,\bar\Delta)$ is a positive integer;
--   2. $N(k,\bar\Delta)\le 2^{C\,(k\bar\Delta)^{c k^2}}$;
--   3. for every $n\ge1$, every generalized $n$-fold matrix $Q$ with $k\times k$ blocks $B^{(i)},D^{(i)}$ whose entries have absolute value at most $\bar\Delta$, and every integral vector $w$, the polyhedron
--
--   $$
--   P=\{z\ge 0:\ Qz=N(k,\bar\Delta)\,w\}
--   $$
--
--   has the integer decomposition property: for every positive integer $a$, every integer point of $aP$ is a sum of $a$ integer points of $P$.
--
--   This explicit version of Ligthart's Corollary 12 supplies the period $N$ used for periodic midpoint convexity of the penalized value function, together with a bound depending only on $k$ and $\bar\Delta$.
-- source:
--   Jansen–Ohnesorge–Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming (STOC 2027 submission #350), Proposition 2.6, p. 5 (citing Ligthart 2026, Corollary 12)

import Mathlib
import Definitions.hex_e7.hex_1c.Def_FourBlockIP350_Main_Decomposition
import Definitions.hex_7c.hex_f5.Def_FourBlockIP350_Main_IDPPeriod

namespace FourBlockIP350.Main.IDP

theorem idpPeriod_spec : ∃ C c : ℕ, 0 < C ∧ 0 < c ∧ ∀ k Δ : ℕ, 0 < k → 0 < Δ →
    0 < idpPeriod k Δ ∧ idpPeriod k Δ ≤ 2 ^ (C * (k * Δ) ^ (c * k^2)) ∧
      UniformDilation k Δ (idpPeriod k Δ) := by sorry

end FourBlockIP350.Main.IDP
