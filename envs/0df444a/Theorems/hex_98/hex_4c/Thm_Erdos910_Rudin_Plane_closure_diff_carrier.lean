-- Prove2me | Theorems.hex_98.hex_4c.Thm_Erdos910_Rudin_Plane_closure_diff_carrier
-- name    : Erdos910.Rudin.Plane.closure_diff_carrier
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:55.553223+00:00
-- url     : https://prove2.me/theorems/984c2642-2322-5199-b391-bd4e94d6ea9f
-- title:
--   The closure of a section adds its ends
-- statement:
--   A *section* $U$ (`Section`) is $I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ for links $L_i, \dots, L_j$ of a chain $\Gamma_k$, none of which is an end link or contains $a$, $b$ or $c$; its two *ends* are the parts of $\overline U \setminus U$ towards $L_{i-1}$ and towards $L_{j+1}$. Then
--   $$\overline U \setminus U = \operatorname{end}_0(U) \cup \operatorname{end}_1(U).$$
--
--   _Role:_ coordinate-free description of the ends.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Sections.lean#L35-L45

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.closure_diff_carrier (U : Section Q) : closure U.carrier \ U.carrier = U.ends := by sorry
