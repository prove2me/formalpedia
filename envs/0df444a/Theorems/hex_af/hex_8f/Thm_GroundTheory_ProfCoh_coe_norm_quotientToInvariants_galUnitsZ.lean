-- Prove2me | Theorems.hex_af.hex_8f.Thm_GroundTheory_ProfCoh_coe_norm_quotientToInvariants_galUnitsZ
-- name    : GroundTheory.ProfCoh.coe_norm_quotientToInvariants_galUnitsZ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:07:34.62377+00:00
-- url     : https://prove2.me/theorems/af8f850f-9545-5dfe-8aee-baffb3058b97
-- title:
--   Prof Coh: coe norm quotient To Invariants gal Units Z
-- statement:
--   The Prof Coh construction uses the coe norm quotient To Invariants gal Units Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean#L126-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean#L126-L158

import Mathlib
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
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
open CategoryTheory groupCohomology GroundTheory.GroupCoh IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem GroundTheory.ProfCoh.coe_norm_quotientToInvariants_galUnitsZ (U : OpenNormalSubgroup Gal(L/K))
    [Fintype (Gal(L/K) ⧸ (U : Subgroup Gal(L/K)))]
    (m : Representation.invariants ((galUnitsZ K L).ρ.comp (U : Subgroup Gal(L/K)).subtype)) :
    ((Additive.toMul
        ((((galUnitsZ K L).quotientToInvariants (U : Subgroup Gal(L/K))).ρ.norm m :
          Representation.invariants ((galUnitsZ K L).ρ.comp (U : Subgroup Gal(L/K)).subtype)) :
            Additive Lˣ) : Lˣ) : L) =
      algebraMap K L (Algebra.norm K (⟨((Additive.toMul m.1 : Lˣ) : L),
        mem_fixedField_of_mem_invariants_galUnits (U : Subgroup Gal(L/K)) (v := m.1) m.2⟩ :
          fixedField (U : Subgroup Gal(L/K)))) := by sorry
