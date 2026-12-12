-- Prove2me | Theorems.hex_c7.hex_3f.Thm_P06BagLiftTheorem
-- name    : P06BagLiftTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:14:59.016393+00:00
-- url     : https://prove2.me/theorems/c73f7f66-fc52-5e48-849b-9cb0c266f38b
-- title:
--   A bounded-width multilinear contraction with a formal Boolean-ideal correction
-- statement:
--   Over $\mathbb F_2$, every valid nice bag decomposition of a product gives a multilinear representative $H$ and a linear correction $L$ with $F=H+L(x,B)$ and $L(x,0)=0$, $B_i=x_i^2+x_i$. For each boundary state, $\deg H\le D+K$ and every nonzero correction coefficient has degree at most $D+K-2$, so source degree is at most $D+K-1$ (the correction vanishes if $K=0$). Here $D$ is the sum of factor degree bounds and $K$ counts forget nodes. Tables depend only on the bag restriction; for width $w$ and size $s$ the binary arithmetic work is bounded by $2^w s(10s+7+4|V|)$.
-- source:
--   P06 bounded-width bag interpolation, 12 December 2026 at 17:19 UTC; direct forget-node divided differences.

import Definitions.hex_68.hex_3e.Def_P06BagLift

theorem P06BagLiftTheorem : ∀ (V : Type) [DecidableEq V] [Fintype V] (t : P06BagLift.Tree V), t.Valid → t.Result := by sorry
