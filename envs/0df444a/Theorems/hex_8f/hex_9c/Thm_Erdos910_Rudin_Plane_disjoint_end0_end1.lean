-- Prove2me | Theorems.hex_8f.hex_9c.Thm_Erdos910_Rudin_Plane_disjoint_end0_end1
-- name    : Erdos910.Rudin.Plane.disjoint_end0_end1
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:16.070384+00:00
-- url     : https://prove2.me/theorems/8f9c7c53-bdc8-5969-bd4f-64c6b419cff4
-- title:
--   The two ends of a section are disjoint
-- statement:
--   A *section* $U$ (`Section`) is $I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ for links $L_i, \dots, L_j$ of a chain $\Gamma_k$, none of which is an end link or contains $a$, $b$ or $c$; its two *ends* are the parts of $\overline U \setminus U$ towards $L_{i-1}$ and towards $L_{j+1}$. Then
--   $$\operatorname{end}_0(W) \cap \operatorname{end}_1(W) = \emptyset.$$
--
--   _Role:_ basic fact about sections.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/StripG.lean#L39-L51

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.disjoint_end0_end1 (W : Section Q) : Disjoint W.end0 W.end1 := by sorry
