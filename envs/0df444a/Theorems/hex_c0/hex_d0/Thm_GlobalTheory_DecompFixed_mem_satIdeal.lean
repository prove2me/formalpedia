-- Prove2me | Theorems.hex_c0.hex_d0.Thm_GlobalTheory_DecompFixed_mem_satIdeal
-- name    : GlobalTheory.DecompFixed.mem_satIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:30:18.359172+00:00
-- url     : https://prove2.me/theorems/c0d0917d-eeae-5dc5-84d6-bfa8773f0f20
-- title:
--   Decomp Fixed: mem sat Ideal
-- statement:
--   The Decomp Fixed construction uses the mem sat Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L41-L43

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecompFixed
open Pointwise
variable (A : Type) {B : Type} [CommRing A] [CommRing B] [Algebra A B] (G : Type) [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

theorem GlobalTheory.DecompFixed.mem_satIdeal {q : Ideal B} [q.IsPrime] {J : Ideal (decompFixed A G q)}
    {y : decompFixed A G q} :
    y ∈ satIdeal A G q J ↔ ∃ b : decompFixed A G q, (b : B) ∉ q ∧ b * y ∈ J := by sorry
