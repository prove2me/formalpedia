-- Prove2me | Theorems.hex_b5.hex_5d.Thm_GlobalTheory_DecompFixed_exists_mul_mem_map
-- name    : GlobalTheory.DecompFixed.exists_mul_mem_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:00:51.685279+00:00
-- url     : https://prove2.me/theorems/b55ddef2-01bd-55ec-b29c-f36e6ad87c8e
-- title:
--   Decomp Fixed: exists mul mem map
-- statement:
--   The Decomp Fixed construction uses the exists mul mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L207-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproxIntegralClosure.lean#L207-L316

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open Pointwise IsLocalRing Polynomial
variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B]

theorem GlobalTheory.DecompFixed.exists_mul_mem_map [IsLocalRing A] [Algebra.IsInvariant A B G] (q : Ideal B)
    [q.IsMaximal] (u : B)
    (hu : ∀ g : G, g • q = q → g • u = u) (hu1 : u - 1 ∈ q)
    (hu2 : ∀ g : G, g • q ≠ q → g • u ∈ q)
    (x : decompFixed A G q) (hxq : (x : B) ∈ q) :
    ∃ b : decompFixed A G q, (b : B) ∉ q ∧
      b * x ∈ (maximalIdeal A).map (algebraMap A (decompFixed A G q)) := by sorry
