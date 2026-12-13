-- Prove2me | Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
-- name    : Erdos910.Rudin.Plane.carrier_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:17.443383+00:00
-- url     : https://prove2.me/theorems/baaeab11-a738-5427-a379-e2fcb49b0de5
-- title:
--   A section in coordinates
-- statement:
--   A *section* $U$ (`Section`) is $I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ for links $L_i, \dots, L_j$ of a chain $\Gamma_k$, none of which is an end link or contains $a$, $b$ or $c$; its two *ends* are the parts of $\overline U \setminus U$ towards $L_{i-1}$ and towards $L_{j+1}$. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Then
--   $$U = \varphi_k\big((i, j+1) \times H_U\big).$$
--
--   _Role:_ the basic description of a section used throughout §1.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L566-L611

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q)

theorem Erdos910.Rudin.Plane.carrier_eq : U.carrier = (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by sorry
