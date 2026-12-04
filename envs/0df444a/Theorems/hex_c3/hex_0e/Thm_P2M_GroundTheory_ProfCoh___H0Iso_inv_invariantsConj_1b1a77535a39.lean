-- Prove2me | Theorems.hex_c3.hex_0e.Thm_P2M_GroundTheory_ProfCoh___H0Iso_inv_invariantsConj_1b1a77535a39
-- name    : P2M_GroundTheory_ProfCoh___H0Iso_inv_invariantsConj_1b1a77535a39
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:35.299373+00:00
-- url     : https://prove2.me/theorems/c30ef1f5-9012-5d96-b6a5-4854c6e109d6
-- title:
--   P2 M Ground Theory Prof Coh   H0 Iso inv invariants Conj 1b1a77535a39: P2 M Ground Theory Prof Coh   H0 Iso inv invariants Conj 1b1a77535a39
-- statement:
--   The P2 M Ground Theory Prof Coh   H0 Iso inv invariants Conj 1b1a77535a39 construction uses the P2 M Ground Theory Prof Coh   H0 Iso inv invariants Conj 1b1a77535a39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/H0IsoHomCohomologyClassZero.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/H0IsoHomCohomologyClassZero.lean#L78-L87

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]

theorem P2M_GroundTheory_ProfCoh___H0Iso_inv_invariantsConj_1b1a77535a39 {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁]
    [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃] (hS : S.ShortExact) (g : G)
    (a : (Rep.res N.subtype S.X₃).ρ.invariants) :
    (_root_.GroundTheory.ProfCoh.δ (shortExact_map_res N hS) 0 1 rfl).hom
        ((_root_.GroundTheory.ProfCoh.H0Iso (Rep.res N.subtype S.X₃)).inv.hom (invariantsConj S.X₃ N g a)) =
      (cohomologyConj S.X₁ N 1 g).hom
        ((_root_.GroundTheory.ProfCoh.δ (shortExact_map_res N hS) 0 1 rfl).hom ((_root_.GroundTheory.ProfCoh.H0Iso (Rep.res N.subtype S.X₃)).inv.hom a)) := by sorry

alias «GroundTheory».«ProfCoh».«δ_H0Iso_inv_invariantsConj» := P2M_GroundTheory_ProfCoh___H0Iso_inv_invariantsConj_1b1a77535a39
