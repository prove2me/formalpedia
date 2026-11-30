-- Prove2me | Theorems.hex_99.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CosetGroupMembership_mem_cosetGrp
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CosetGroupMembership.mem_cosetGrp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:06:39.928803+00:00
-- url     : https://prove2.me/theorems/99c8c654-abcd-5cd0-96e5-27f2bb986bcd
-- title:
--   Coset Group Membership: mem coset Grp
-- statement:
--   The Coset Group Membership construction uses the mem coset Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/CosetGroupMembership.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/CosetGroupMembership.lean#L74-L80

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CosetGroupMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CosetGroupMembership
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct

theorem GlobalTheory.IndefiniteRowSideFullHecke.CosetGroupMembership.mem_cosetGrp {G : Type} [Group G] (Γ K : Subgroup G) (y x : G) :
    x ∈ cosetGrp Γ K y ↔ x ∈ Γ ∧ y⁻¹ * x * y ∈ K := by sorry
