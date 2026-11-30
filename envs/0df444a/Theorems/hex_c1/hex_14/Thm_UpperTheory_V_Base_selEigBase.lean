-- Prove2me | Theorems.hex_c1.hex_14.Thm_UpperTheory_V_Base_selEigBase
-- name    : UpperTheory.V.Base.selEigBase
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:30:41.704731+00:00
-- url     : https://prove2.me/theorems/c1143d5c-a1c6-4bb1-a74e-dcac74cebea6
-- title:
--   Base: sel Eig Base
-- statement:
--   The Base construction uses the sel Eig Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/SelEigBase.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/SelEigBase.lean#L7-L18

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
import Definitions.hex_40.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelTwist
import Definitions.hex_ca.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelUnit
import Definitions.hex_71.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_SelEigBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal UpperTheory.V.Base

theorem UpperTheory.V.Base.selEigBase :
    ∀ (R G M : Type) [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M]
      [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [DiscreteTopology M] (ρ : Representation R G M) (ρ' : Representation R G M) (θ : G →* Rˣ), (∀ g m, ρ g m = ((θ g : Rˣ) : R) • ρ' g m) → ContAction ρ' →
      ∀ (U W : Subgroup G) [U.Normal], U ≤ W → (∀ u ∈ U, θ u = 1) → IsOpen (U.subgroupOf W : Set W) → IsUnit (U.relIndex W : R) →
      ∀ (𝒟 : Set (Subgroup G)) (h𝒟 : ConjStable 𝒟), Module.length R (selEig ρ U h𝒟 W (θ.comp W.subtype)) = Module.length R (LocSel ρ' W 𝒟) := by sorry
