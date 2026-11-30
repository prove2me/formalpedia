-- Prove2me | Theorems.hex_8c.hex_b5.Thm_GlobalTheory_TorusOrbitLat_mem_mulLat_unit
-- name    : GlobalTheory.TorusOrbitLat.mem_mulLat_unit
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:05:37.157808+00:00
-- url     : https://prove2.me/theorems/8cb5baaf-acc9-4812-a98e-f86d4bf795a7
-- title:
--   Torus Orbit Lat: mem mul Lat unit
-- statement:
--   The Torus Orbit Lat construction uses the mem mul Lat unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorusOrbitLatticeCountBoundedByRho.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorusOrbitLatticeCountBoundedByRho.lean#L21-L28

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_9f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorusOrbitLatticeCountBoundedByRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.UnitLemma Polynomial
open GlobalTheory GlobalTheory.TorusOrbitLat
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A]

theorem GlobalTheory.TorusOrbitLat.mem_mulLat_unit (u : Aˣ) (L : Submodule O A) (w : A) :
    w ∈ mulLat O (u : A) L ↔ ((u⁻¹ : Aˣ) : A) * w ∈ L := by sorry
