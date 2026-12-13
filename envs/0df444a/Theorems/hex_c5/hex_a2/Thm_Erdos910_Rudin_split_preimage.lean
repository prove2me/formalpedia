-- Prove2me | Theorems.hex_c5.hex_a2.Thm_Erdos910_Rudin_split_preimage
-- name    : Erdos910.Rudin.split_preimage
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:11.360462+00:00
-- url     : https://prove2.me/theorems/c5a24713-4124-5b66-9927-55ae21c787ca
-- title:
--   Closed connected sets in an injective image cannot be split
-- statement:
--   Let $K \subseteq \mathbb{R}^2$ be compact, $\varphi$ continuous and injective on $K$ with values in a Hausdorff space, and $X \subseteq \varphi(K)$ closed and preconnected. If closed sets $A, B$ cover the preimage $\{p \in K : \varphi(p) \in X\}$ and are disjoint on it, then this preimage lies entirely in $A$ or entirely in $B$.
--
--   _Role:_ transfers connectedness arguments to the coordinates of a stage.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L49-L84

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
variable {Z : Type*} [TopologicalSpace Z]

theorem Erdos910.Rudin.split_preimage [T2Space Z] {K : Set (ℝ × ℝ)} {φ : ℝ × ℝ → Z} (hK : IsCompact K)
    (hφ : ContinuousOn φ K) (hinj : InjOn φ K) {X : Set Z} (hXp : IsPreconnected X)
    (hXc : IsClosed X) (hXK : X ⊆ φ '' K) {A B : Set (ℝ × ℝ)} (hA : IsClosed A)
    (hB : IsClosed B) (hcov : ∀ p ∈ K, φ p ∈ X → p ∈ A ∨ p ∈ B)
    (hdis : ∀ p ∈ K, φ p ∈ X → p ∈ A → p ∉ B) :
    (∀ p ∈ K, φ p ∈ X → p ∈ A) ∨ (∀ p ∈ K, φ p ∈ X → p ∈ B) := by sorry
