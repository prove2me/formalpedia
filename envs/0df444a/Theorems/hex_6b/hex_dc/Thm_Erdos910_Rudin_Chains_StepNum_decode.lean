-- Prove2me | Theorems.hex_6b.hex_dc.Thm_Erdos910_Rudin_Chains_StepNum_decode
-- name    : Erdos910.Rudin.Chains.StepNum.decode
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:43.961517+00:00
-- url     : https://prove2.me/theorems/6bdcc4b7-fada-539e-b083-c1e797f1ff39
-- title:
--   Decoding the step map over a run
-- statement:
--   Stage $n+1$ sits inside stage $n$ through the step map (`stepMap`, `stepOf`): the new strip is folded once and runs as an outgoing lane over the right run and a returning lane back over both runs, with $N \ge 6$ new links in each old link. Let $x$ lie in a run of the old strip and let $p$ be a point of the new strip with $\mathrm{step}(p) = (x, y)$. Then either $p$ is on the outgoing lane, $x \ge m + 1$, $p = (xN - u,\ Ny - 1)$ and $y \le 2/N$; or $p$ is on the returning lane, $p = (u + 2k + 1 - xN,\ 5 - Ny)$ and $y \ge 4/N$.
--
--   _Role:_ inverts the step map, so points of later stages can be located.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L82-L124

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem Erdos910.Rudin.Chains.StepNum.decode {x y : ℝ} (hx : Good L m x) {p : ℝ × ℝ} (hp : p ∈ rect L')
    (hMp : stepMap N u k p = (x, y)) :
    ((m : ℝ) + 1 ≤ x ∧ p = (x * N - u, N * y - 1) ∧ y ≤ 2 / N) ∨
    (p = (u + 2 * k + 1 - x * N, 5 - N * y) ∧ 4 / N ≤ y) := by sorry
