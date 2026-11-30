-- Prove2me | Theorems.hex_af.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ValLift_valAt_of_stalkMap_surjective
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ValLift.valAt_of_stalkMap_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:46:28.972304+00:00
-- url     : https://prove2.me/theorems/af8c0f17-8ce8-4fa4-aeda-5c36d87ddaad
-- title:
--   Val Lift: val At of stalk Map surjective
-- statement:
--   The Val Lift construction uses the val At of stalk Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValueAlongStalkSurjection.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValueAlongStalkSurjection.lean#L9-L30

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_fb.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueAlongStalkSurjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ValLift

theorem GlobalTheory.CompanionTheory.Ar.Flat.ValLift.valAt_of_stalkMap_surjective : ∀ (X₀ X' : Scheme.{0}) (Ω R : Type) [Field Ω] [CommRing R] [IsLocalRing R]
    (ξ : Spec (CommRingCat.of Ω) ⟶ X₀) (ξ' : Spec (CommRingCat.of Ω) ⟶ X') (π : X' ⟶ X₀)
    (z : Spec (CommRingCat.of R) ⟶ X') (a : Ω) (r : R), ξ' ≫ π = ξ →
    Function.Surjective (π.stalkMap (centre z)).hom → ValAt ξ' z a r → ValAt ξ (z ≫ π) a r := by sorry
