-- Prove2me | Theorems.hex_c5.hex_73.Thm_CrystallineSemistableComparison_HT_pd_id
-- name    : CrystallineSemistableComparison.HT.pd_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:45:43.451285+00:00
-- url     : https://prove2.me/theorems/c573338a-aaf4-525c-abca-e4934d98009a
-- title:
--   HT: pd id
-- statement:
--   The HT construction uses the pd id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/RedPullPd.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/RedPullPd.lean#L48-L55

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg

theorem CrystallineSemistableComparison.HT.pd_id {O : Type} [CommRing O] {F : B.Fn O} {b : Base} {h : b.t = 1} {κ : O →+* b.R ⧸ b.I} {Λ : Type} [CommRing Λ]
    {c : Λ →+* b.R} {σ : b.R →+* b.R} (m : Mor (F.cr b h κ) (F.cr b h κ) σ) (hc : ∀ a, σ (c a) = c (RingHom.id Λ a))
    (hσ : ∀ r, σ r = r) (hpt : ∀ (B₀ : CommRingCat.{0}) (y : (F.cr b h κ).Pt.obj B₀), (m.pt.app B₀ y).1.2 = y.1.2)
    (r j : ℕ) (x : CH.H (B.pdS (F.cr b h κ) c r).fn j) : (pdOm (c := c) (c' := c) m (RingHom.id Λ) hc r).pull j x = x := by sorry
