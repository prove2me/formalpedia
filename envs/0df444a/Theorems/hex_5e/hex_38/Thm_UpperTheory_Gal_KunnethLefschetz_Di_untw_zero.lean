-- Prove2me | Theorems.hex_5e.hex_38.Thm_UpperTheory_Gal_KunnethLefschetz_Di_untw_zero
-- name    : UpperTheory.Gal.KunnethLefschetz.Di.untw_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:16:53.809131+00:00
-- url     : https://prove2.me/theorems/5e388f78-22cc-5b36-9298-7b41b0ec5512
-- title:
--   Di: untw zero
-- statement:
--   The Di construction uses the untw zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/UntwZero.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/UntwZero.lean#L45-L51

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_7f.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_UntwZero
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di

theorem UpperTheory.Gal.KunnethLefschetz.Di.untw_zero (q : ℕ) {X : Scheme.{0}} (ρ : Ht q (sch.obj X) 0 (-1)) : untw q 0 ρ = 0 := by sorry
