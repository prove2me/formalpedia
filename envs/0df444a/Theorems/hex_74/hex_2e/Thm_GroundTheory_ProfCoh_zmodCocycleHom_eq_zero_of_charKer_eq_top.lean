-- Prove2me | Theorems.hex_74.hex_2e.Thm_GroundTheory_ProfCoh_zmodCocycleHom_eq_zero_of_charKer_eq_top
-- name    : GroundTheory.ProfCoh.zmodCocycleHom_eq_zero_of_charKer_eq_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:53.966727+00:00
-- url     : https://prove2.me/theorems/742e3485-74e1-5116-8099-61c423957a66
-- title:
--   Prof Coh: zmod Cocycle Hom eq zero of char Ker eq top
-- statement:
--   The Prof Coh construction uses the zmod Cocycle Hom eq zero of char Ker eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L256-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L256-L264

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

theorem GroundTheory.ProfCoh.zmodCocycleHom_eq_zero_of_charKer_eq_top (hn : (n : K) ≠ 0) (U : OpenSubgroup Gal(Ksep/K))
    (z : cocycles (zmodRep.{0} (U : Subgroup Gal(Ksep/K)) n) 1)
    (h : charKer (charAdd (openChar n U z)) = ⊤) (g : (U : Subgroup Gal(Ksep/K))) :
    zmodCocycleHom z g = 0 := by sorry
