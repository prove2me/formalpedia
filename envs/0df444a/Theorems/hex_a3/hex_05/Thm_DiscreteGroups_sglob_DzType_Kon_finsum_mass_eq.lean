-- Prove2me | Theorems.hex_a3.hex_05.Thm_DiscreteGroups_sglob_DzType_Kon_finsum_mass_eq
-- name    : DiscreteGroups.sglob.DzType.Kon.finsum_mass_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:07.497693+00:00
-- url     : https://prove2.me/theorems/a3050e3e-178f-5815-97b0-e5849552844d
-- title:
--   Kon: finsum mass eq
-- statement:
--   The Kon construction uses the finsum mass eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MassEqZeroOfNotPrimary.lean#L85-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MassEqZeroOfNotPrimary.lean#L85-L105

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

theorem DiscreteGroups.sglob.DzType.Kon.finsum_mass_eq (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (φ : Module.End F V → ℂ) (X : F[X] → ℂ) :
    ∑ᶠ P ∈ {P : F[X] | P.Monic ∧ P.natDegree = Module.finrank F V ∧ P.coeff 0 ≠ 0}, mass φ P * X P =
      ∑ P ∈ polys (F := F) V, mass φ P * X P := by sorry
