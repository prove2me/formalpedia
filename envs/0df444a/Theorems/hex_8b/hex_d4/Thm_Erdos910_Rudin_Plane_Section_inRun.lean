-- Prove2me | Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
-- name    : Erdos910.Rudin.Plane.Section.inRun
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:11.216046+00:00
-- url     : https://prove2.me/theorems/8bd46be3-6249-5429-b308-6beded0b0448
-- title:
--   A section lies over one run
-- statement:
--   A *section* $U$ (`Section`) is $I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ for links $L_i, \dots, L_j$ of a chain $\Gamma_k$, none of which is an end link or contains $a$, $b$ or $c$; its two *ends* are the parts of $\overline U \setminus U$ towards $L_{i-1}$ and towards $L_{j+1}$. If $x, x' \in [i, j+1]$, then $x$ and $x'$ lie in the same run of the stage of $\Gamma_{k+1}$ in which the section's links are taken.
--
--   The middle link $m$ of a stage of length $L$ splits its strip into two *runs*, $[1, m]$ and $[m+1, L-1]$ (`Good`, `InRun`).
--
--   _Role:_ makes the product structure of $I$ available on sections.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L477-L497

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.Section.inRun (U : Section Q) {x x' : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1))
    (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1)) :
    InRun (stages (base planeHomeomorph) (U.k + 1)).L (stages (base planeHomeomorph) (U.k + 1)).m
      x x' := by sorry
