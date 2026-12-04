-- Prove2me | Theorems.hex_6c.hex_65.Thm_GroundTheory_ProfCoh_transportLocal_pi_cup
-- name    : GroundTheory.ProfCoh.transportLocal_pi_cup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:50.430636+00:00
-- url     : https://prove2.me/theorems/6c654ce8-93b8-58f2-8a2a-30192dd7fa3f
-- title:
--   Prof Coh: transport Local pi cup
-- statement:
--   The Prof Coh construction uses the transport Local pi cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransport.lean#L226-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseTransport.lean#L226-L254

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
noncomputable section
variable {k G G' : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {ι ι' : Type u} {H : ι → Type u}
  {H' : ι' → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
  [∀ j, Group (H' j)] [∀ j, TopologicalSpace (H' j)] [∀ j, IsTopologicalGroup (H' j)]
  (φ : ∀ i, H i →ₜ* G) (φ' : ∀ j, H' j →ₜ* G') (θ : G ≃ₜ* G') (e : ι ≃ ι') (ψ : ∀ i, H i ≃ₜ* H' (e i))
  (hcomm : ∀ i h, θ (φ i h) = φ' (e i) (ψ i h))
variable {A' B' C' : Rep.{u} k G'} [IsDiscreteRep A'] [IsDiscreteRep B'] [IsDiscreteRep C']
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  (fA : Rep.res θ.toMulEquiv.toMonoidHom A' ⟶ A) (fB : Rep.res θ.toMulEquiv.toMonoidHom B' ⟶ B)
  (fC : Rep.res θ.toMulEquiv.toMonoidHom C' ⟶ C) (μ' : A' ⊗ B' ⟶ C') (μ : A ⊗ B ⟶ C)
  (hμ : (Rep.resFunctor θ.toMulEquiv.toMonoidHom).map μ' ≫ fC =
    resTensorHom θ.toMulEquiv.toMonoidHom fA fB ≫ μ)
omit [IsTopologicalGroup G] [IsTopologicalGroup G']
include hμ

theorem GroundTheory.ProfCoh.transportLocal_pi_cup {r s n : ℕ} (hh : r + s = n)
    (y₀ : (piComplex fun j => cochainsComplex (Rep.res (φ' j).toMonoidHom A')).X r)
    (w₀ : (piComplex fun j => cochainsComplex (Rep.res (φ' j).toMonoidHom B')).X s) :
    ((transportLocal φ φ' θ e ψ hcomm fC).f n).hom
        ((LeibnizPairing.pi fun j => cupLeibniz (A := Rep.res (φ' j).toMonoidHom A') (B := Rep.res (φ' j).toMonoidHom B')
        (C := Rep.res (φ' j).toMonoidHom C') ((Rep.resFunctor (φ' j).toMonoidHom).map μ')).μ hh y₀ w₀) =
      (LeibnizPairing.pi fun i => cupLeibniz (A := Rep.res (φ i).toMonoidHom A) (B := Rep.res (φ i).toMonoidHom B)
        (C := Rep.res (φ i).toMonoidHom C) ((Rep.resFunctor (φ i).toMonoidHom).map μ)).μ hh
        (((transportLocal φ φ' θ e ψ hcomm fA).f r).hom y₀) (((transportLocal φ φ' θ e ψ hcomm fB).f s).hom w₀) := by sorry
