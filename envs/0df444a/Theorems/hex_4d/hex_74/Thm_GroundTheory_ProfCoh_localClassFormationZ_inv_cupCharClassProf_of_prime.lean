-- Prove2me | Theorems.hex_4d.hex_74.Thm_GroundTheory_ProfCoh_localClassFormationZ_inv_cupCharClassProf_of_prime
-- name    : GroundTheory.ProfCoh.localClassFormationZ_inv_cupCharClassProf_of_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:34:13.741975+00:00
-- url     : https://prove2.me/theorems/4d74497b-5bd3-56bb-a5d8-857181160824
-- title:
--   Prof Coh: local Class Formation Z inv cup Char Class Prof of prime
-- statement:
--   The Prof Coh construction uses the local Class Formation Z inv cup Char Class Prof of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L141-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L141-L215

import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.CupSymbolPrime
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]

theorem GroundTheory.ProfCoh.localClassFormationZ_inv_cupCharClassProf_of_prime (E : IntermediateField K Ω)
    [FiniteDimensional K E] (χ : Additive Gal(Ω/K) →ₜ+ QZ)
    (π : Abstract.fixedModule Ωˣ ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)))
    (hπ : (localClassFieldData K Ω).valuation (fixingOpenSubgroup E) π = Multiplicative.ofAdd 1)
    (σ : ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)))
    (hσ : (localClassFieldData K Ω).relDeg (fixingOpenSubgroup E) σ = Multiplicative.ofAdd 1)
    (hχ : ∀ g ∈ ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)) ⊓
      (localClassFieldData K Ω).deg.ker, χ (Additive.ofMul g) = 0) :
    (localClassFormationZ K Ω).inv (fixingOpenSubgroup E)
      ((cupCharClassProf (Rep.res ((fixingOpenSubgroup E : OpenSubgroup Gal(Ω/K)) :
          Subgroup Gal(Ω/K)).subtype (galUnitsZ K Ω))
        (contCharComp χ _ (continuous_subgroup_subtype _))).hom
          (fixedToInvariants _ π)) = χ (Additive.ofMul (σ : Gal(Ω/K))) := by sorry
