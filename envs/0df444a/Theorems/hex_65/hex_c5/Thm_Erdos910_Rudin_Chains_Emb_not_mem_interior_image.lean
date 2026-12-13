-- Prove2me | Theorems.hex_65.hex_c5.Thm_Erdos910_Rudin_Chains_Emb_not_mem_interior_image
-- name    : Erdos910.Rudin.Chains.Emb.not_mem_interior_image
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:55.182715+00:00
-- url     : https://prove2.me/theorems/65c5ab56-c1ff-5f43-98ba-678823beaa57
-- title:
--   Points approachable from outside are not interior
-- statement:
--   Let $\varphi$ embed the strip $[0, L] \times [0, 1]$ and be open on its interior (`Emb`), let $A \subseteq [0, L] \times [0,1]$ and let $p$ be a point of the strip that is a limit of points of the strip outside $A$. Then
--   $$\varphi(p) \notin \operatorname{int} \varphi(A).$$
--
--   _Role:_ a point-set lemma about the embedded strips.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L385-L401

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E]

theorem Erdos910.Rudin.Chains.Emb.not_mem_interior_image {L : ℕ} {φ : ℝ × ℝ → E} (h : Emb L φ) {A : Set (ℝ × ℝ)}
    (hA : A ⊆ rect L) {p : ℝ × ℝ} (hp : p ∈ rect L)
    (hq : ∀ ε > 0, ∃ q ∈ rect L, q ∉ A ∧ dist q p < ε) : φ p ∉ interior (φ '' A) := by sorry
