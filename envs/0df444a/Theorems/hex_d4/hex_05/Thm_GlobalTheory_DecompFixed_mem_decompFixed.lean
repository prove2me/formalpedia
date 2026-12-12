-- Prove2me | Theorems.hex_d4.hex_05.Thm_GlobalTheory_DecompFixed_mem_decompFixed
-- name    : GlobalTheory.DecompFixed.mem_decompFixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:02:20.621317+00:00
-- url     : https://prove2.me/theorems/d405db9b-d342-59ac-a8fd-20fbb68f762e
-- title:
--   Decomp Fixed: mem decomp Fixed
-- statement:
--   The Decomp Fixed construction uses the mem decomp Fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L19-L20

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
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

theorem GlobalTheory.DecompFixed.mem_decompFixed {q : Ideal B} {x : B} :
    x ∈ decompFixed A G q ↔ ∀ g : G, g • q = q → g • x = x := by sorry
