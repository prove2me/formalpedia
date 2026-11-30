-- Prove2me | Theorems.hex_54.hex_97.Thm_GlobalTheory_Mass_FiniteClasses_of_isCompact_isOpen
-- name    : GlobalTheory.Mass.FiniteClasses.of_isCompact_isOpen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:42:15.562816+00:00
-- url     : https://prove2.me/theorems/54971ff1-23c0-5a5d-9a97-0e5166e118b4
-- title:
--   Finite Classes: of is Compact is Open
-- statement:
--   The Finite Classes construction uses the of is Compact is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L125-L130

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

theorem GlobalTheory.Mass.FiniteClasses.of_isCompact_isOpen [TopologicalSpace G] [IsTopologicalGroup G] (h : FiniteClasses Γ K)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) (hc' : IsCompact (K' : Set G))
    (ho' : IsOpen (K' : Set G)) : FiniteClasses Γ K' := by sorry
