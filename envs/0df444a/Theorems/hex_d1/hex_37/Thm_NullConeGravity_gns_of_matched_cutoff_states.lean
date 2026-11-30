-- Prove2me | Theorems.hex_d1.hex_37.Thm_NullConeGravity_gns_of_matched_cutoff_states
-- name    : NullConeGravity.gns_of_matched_cutoff_states
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T21:52:22.568279+00:00
-- url     : https://prove2.me/theorems/d1371f8d-4f76-5f71-840a-90ca6c253ede
-- title:
--   Incoming GNS embedding from matched normalized cutoff states
-- statement:
--   Let $A$ and $B$ be unital $C^*$-algebras with a unital star homomorphism from $B$ to $A$. Suppose normalized positive cutoff functionals on $A$ converge pointwise and their limits on the image of $B$ agree with a prescribed incoming state. The limiting functional is normalized and positive. Its GNS space has a dense column map whose unit column has norm one and whose matrix elements are the limiting overlaps in Eq. (4.16). Left multiplication acts on those columns, and the incoming GNS space embeds isometrically with its original inner product.
-- source:
--   Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §4.2 and Eq. (4.16). https://arxiv.org/html/2611.34924v1#S4.E16

import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

open Filter
open scoped ComplexOrder InnerProductSpace Topology

theorem NullConeGravity.gns_of_matched_cutoff_states
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ι : B →⋆ₐ[ℂ] A) (incoming : B →ₚ[ℂ] ℂ)
    (cutoff : ℕ → A →ₚ[ℂ] ℂ) (ω : A → ℂ)
    (normalized : ∀ n, cutoff n 1 = 1)
    (limit : ∀ a, Tendsto (fun n => cutoff n a) atTop (𝓝 (ω a)))
    (incoming_limit : ∀ b, Tendsto (fun n => cutoff n (ι b)) atTop (𝓝 (incoming b))) :
    ∃ f : A →ₚ[ℂ] ℂ, ∃ column : A →ₗ[ℂ] f.GNS, ∃ lift : incoming.GNS →ₗᵢ[ℂ] f.GNS,
      (∀ a, f a = ω a) ∧
      (∀ b, f (ι b) = incoming b) ∧
      DenseRange column ∧ ‖column 1‖ = 1 ∧
      (∀ a b, ⟪column a, column b⟫_ℂ = ω (star a * b)) ∧
      (∀ a b, f.gnsStarAlgHom a (column b) = column (a * b)) ∧
      (∀ b, lift (incoming.toPreGNS b : incoming.GNS) = column (ι b)) := by sorry
