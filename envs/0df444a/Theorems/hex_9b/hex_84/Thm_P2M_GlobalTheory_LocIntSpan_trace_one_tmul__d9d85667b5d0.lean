-- Prove2me | Theorems.hex_9b.hex_84.Thm_P2M_GlobalTheory_LocIntSpan_trace_one_tmul__d9d85667b5d0
-- name    : P2M_GlobalTheory_LocIntSpan_trace_one_tmul__d9d85667b5d0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:51.248264+00:00
-- url     : https://prove2.me/theorems/9b844efd-c378-5517-bb0b-21b1932c0076
-- title:
--   P2 M Global Theory Loc Int Span trace one tmul  d9d85667b5d0: P2 M Global Theory Loc Int Span trace one tmul  d9d85667b5d0
-- statement:
--   The P2 M Global Theory Loc Int Span trace one tmul  d9d85667b5d0 construction uses the P2 M Global Theory Loc Int Span trace one tmul  d9d85667b5d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfIsIntegralConj.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfIsIntegralConj.lean#L65-L68

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_bb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsIntegralConj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LocIntSpan

theorem P2M_GlobalTheory_LocIntSpan_trace_one_tmul__d9d85667b5d0 {F E : Type} [Field F] [Field E] [Algebra F E] [Module.Finite F E]
    (R : Type) [CommRing R] [Algebra F R] (e : E) :
    Algebra.trace R (R ⊗[F] E) ((1 : R) ⊗ₜ[F] e) = algebraMap F R (Algebra.trace F E e) := by sorry

alias «GlobalTheory».«LocIntSpan».«trace_one_tmul'» := P2M_GlobalTheory_LocIntSpan_trace_one_tmul__d9d85667b5d0
