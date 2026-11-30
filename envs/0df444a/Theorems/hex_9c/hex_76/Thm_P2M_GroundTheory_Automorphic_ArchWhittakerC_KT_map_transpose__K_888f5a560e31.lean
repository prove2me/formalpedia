-- Prove2me | Theorems.hex_9c.hex_76.Thm_P2M_GroundTheory_Automorphic_ArchWhittakerC_KT_map_transpose__K_888f5a560e31
-- name    : P2M_GroundTheory_Automorphic_ArchWhittakerC_KT_map_transpose__K_888f5a560e31
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:07.30681+00:00
-- url     : https://prove2.me/theorems/9c765fa2-a7fc-51fa-bbdb-763ecdacefd7
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker C KT map transpose  K 888f5a560e31: P2 M Ground Theory Automorphic Arch Whittaker C KT map transpose  K 888f5a560e31
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker C KT map transpose  K 888f5a560e31 construction uses the P2 M Ground Theory Automorphic Arch Whittaker C KT map transpose  K 888f5a560e31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/MultOneC.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/MultOneC.lean#L35-L51

import Mathlib
import Definitions.hex_a0.hex_ac.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsClosedDivisorComponent
import Definitions.hex_31.hex_20.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_MultOneC
import Theorems.hex_b8.hex_d5.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_smul_one_of_commute
import Theorems.hex_10.hex_e4.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_zero_of_forall_inner_map
import Theorems.hex_a7.hex_fa.Thm_GroundTheory_Automorphic_ArchWhittaker_topologicalClosure_span_orbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.KT
open Matrix MeasureTheory Complex Finset
open GroundTheory.Automorphic.ArchWhittaker (topologicalClosure_span_orbit eq_zero_of_forall_inner_map
  eq_smul_one_of_commute)
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

theorem P2M_GroundTheory_Automorphic_ArchWhittakerC_KT_map_transpose__K_888f5a560e31 : Measure.map transposeU μK = μK := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittakerC».«KT».«map_transpose_μK» := P2M_GroundTheory_Automorphic_ArchWhittakerC_KT_map_transpose__K_888f5a560e31
