-- Prove2me | Theorems.hex_d4.hex_30.Thm_DiscreteGroups_sglob_DzType_Kon_mem_polys
-- name    : DiscreteGroups.sglob.DzType.Kon.mem_polys
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:15.661077+00:00
-- url     : https://prove2.me/theorems/d430e01d-802f-5a9e-9f96-40a160ffbd9a
-- title:
--   Kon: mem polys
-- statement:
--   The Kon construction uses the mem polys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MassEqZeroOfNotPrimary.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MassEqZeroOfNotPrimary.lean#L79-L83

import Mathlib
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]

theorem DiscreteGroups.sglob.DzType.Kon.mem_polys {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {P : F[X]} :
    P ∈ polys (F := F) V ↔ (∃ g : Module.End F V, LinearMap.charpoly g = P) ∧
      P ∈ {P : F[X] | P.Monic ∧ P.natDegree = Module.finrank F V ∧ P.coeff 0 ≠ 0} := by sorry
