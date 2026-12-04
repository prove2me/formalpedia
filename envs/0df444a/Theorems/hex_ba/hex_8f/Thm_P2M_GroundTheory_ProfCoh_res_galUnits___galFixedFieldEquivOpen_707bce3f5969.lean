-- Prove2me | Theorems.hex_ba.hex_8f.Thm_P2M_GroundTheory_ProfCoh_res_galUnits___galFixedFieldEquivOpen_707bce3f5969
-- name    : P2M_GroundTheory_ProfCoh_res_galUnits___galFixedFieldEquivOpen_707bce3f5969
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:32.554377+00:00
-- url     : https://prove2.me/theorems/ba8fee10-47e0-57fd-bce7-dcf51d712972
-- title:
--   P2 M Ground Theory Prof Coh res gal Units   gal Fixed Field Equiv Open 707bce3f5969: P2 M Ground Theory Prof Coh res gal Units   gal Fixed Field Equiv Open 707bce3f5969
-- statement:
--   The P2 M Ground Theory Prof Coh res gal Units   gal Fixed Field Equiv Open 707bce3f5969 construction uses the P2 M Ground Theory Prof Coh res gal Units   gal Fixed Field Equiv Open 707bce3f5969 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L217-L223

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem P2M_GroundTheory_ProfCoh_res_galUnits___galFixedFieldEquivOpen_707bce3f5969 (U : OpenSubgroup Gal(Ksep/K))
    (σ : Gal(Ksep/fixedField (U : Subgroup Gal(Ksep/K)))) (x : Additive Ksepˣ) :
    (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep)).ρ (galFixedFieldEquivOpen U σ) x =
      (galUnitsZ (fixedField (U : Subgroup Gal(Ksep/K))) Ksep).ρ σ x := by sorry

alias «GroundTheory».«ProfCoh».«res_galUnits_ρ_galFixedFieldEquivOpen» := P2M_GroundTheory_ProfCoh_res_galUnits___galFixedFieldEquivOpen_707bce3f5969
