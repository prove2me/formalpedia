-- Prove2me | Theorems.hex_57.hex_ae.Thm_GlobalTheory_unit_mem_identityComponents
-- name    : GlobalTheory.unit_mem_identityComponents
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:40:27.976531+00:00
-- url     : https://prove2.me/theorems/57aeb21b-a897-55e2-a25d-1af02db408b4
-- title:
--   Global Theory: unit mem identity Components
-- statement:
--   The Global Theory construction uses the unit mem identity Components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitMemIdentityComponents.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitMemIdentityComponents.lean#L12-L22

import Mathlib
import Definitions.hex_6c.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IdentityComponentOpen_d12b41cbe53351ef
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdentityComponentsSmoothGroupSchemeMulMemStatement
import Definitions.hex_3f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemConnectedComponentInFibreStatement
import Definitions.hex_3c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupSchemeOfIsOpenStableStatement
import Definitions.hex_a1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIdentityComponentsSmoothGroupSchemeStatement
import Definitions.hex_c7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMemIdentityComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace TensorProduct
open scoped CategoryTheory.Obj
open GlobalTheory

theorem GlobalTheory.unit_mem_identityComponents (S : Scheme.{0}) (G : Over S) [GrpObj G] (s : S) :
    (η[G]).left s ∈ {x : G.left | x ∈ connectedComponentIn (G.hom ⁻¹' {G.hom x}) ((η[G]).left (G.hom x))} := by sorry
