-- Prove2me | Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
-- name    : Erdos910.Rudin.Plane.I_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:06.184911+00:00
-- url     : https://prove2.me/theorems/b56c6214-7085-5bf9-8546-c79ce13800b1
-- title:
--   I in the coordinates of a stage
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. For every $k$,
--   $$I = \varphi_k(I_{k+1}),$$
--   where $\varphi_k$ is the embedding of the stage of $\Gamma_k$ and $I_{k+1}$ is $I$ written in its coordinates (`Islice`).
--
--   _Role:_ lets statements about $I$ be checked in the coordinates of any stage.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L452-L463

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.I_eq (k : ℕ) : Q.I = (stage k).φ '' Islice (base planeHomeomorph) (k + 1) := by sorry
