-- Prove2me | Theorems.hex_60.hex_51.Thm_GlobalTheory_Mass_classMass_eq_finsum_out
-- name    : GlobalTheory.Mass.classMass_eq_finsum_out
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:09:33.890479+00:00
-- url     : https://prove2.me/theorems/605143c2-e1c6-5ce6-ab17-3025edce09ad
-- title:
--   Mass: class Mass eq finsum out
-- statement:
--   The Mass construction uses the class Mass eq finsum out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L50-L53

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
variable {G : Type} [Group G]
variable {Γ K K' : Subgroup G}

theorem GlobalTheory.Mass.classMass_eq_finsum_out (Γ K : Subgroup G) :
    classMass Γ K = ∑ᶠ c : ClassSet Γ K, ((Nat.card (stabAt Γ K c.out) : ℝ))⁻¹ := by sorry
