-- Prove2me | Theorems.hex_85.hex_fd.Thm_GroundTheory_ProfCoh_toFun_eq_modN_add_torsN
-- name    : GroundTheory.ProfCoh.toFun_eq_modN_add_torsN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:39.138479+00:00
-- url     : https://prove2.me/theorems/85fd78a1-a894-5cbc-8b56-12c80e61f2c9
-- title:
--   Prof Coh: to Fun eq mod N add tors N
-- statement:
--   The Prof Coh construction uses the to Fun eq mod N add tors N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L194-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean#L194-L246

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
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
open CategoryTheory
universe u
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] [CompactSpace N] {Γ : Type*} [Group Γ] (π : G →* Γ)
  (hπ : Function.Surjective π) (hker : π.ker ≤ N)
variable {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {l : ℕ} {f : T ⟶ O} {w : f ≫ (l • 𝟙 O) = 0} (hS : (ShortComplex.mk f (l • 𝟙 O) w).ShortExact)
include hS

theorem GroundTheory.ProfCoh.toFun_eq_modN_add_torsN (d : AdditiveFunction.{u} l Γ) (i : ℕ)
    [Finite (ModN (cohomology (Rep.res N.subtype O) i) l)]
    [Finite (TorsN (cohomology (Rep.res N.subtype O) (i + 1)) l)]
    {X : Type u} [AddCommGroup X] [Module (ZMod l) X] [Finite X] (ρX : Representation (ZMod l) Γ X)
    (e : X ≃+ cohomology (Rep.res N.subtype T) (i + 1))
    (he : ∀ (g : G) (x : X), e (ρX (π g) x) = (cohomologyConj T N (i + 1) g).hom (e x)) :
    d.toFun X ρX =
      (letI := conjActionOf N π hπ hker O i;
        d.toFun (ModN (cohomology (Rep.res N.subtype O) i) l)
          (modNRep Γ (cohomology (Rep.res N.subtype O) i) l)) +
      (letI := conjActionOf N π hπ hker O (i + 1);
        d.toFun (TorsN (cohomology (Rep.res N.subtype O) (i + 1)) l)
          (torsNRep Γ (cohomology (Rep.res N.subtype O) (i + 1)) l)) := by sorry
