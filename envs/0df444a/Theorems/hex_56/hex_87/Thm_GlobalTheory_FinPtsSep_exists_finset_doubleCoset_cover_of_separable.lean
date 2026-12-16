-- Prove2me | Theorems.hex_56.hex_87.Thm_GlobalTheory_FinPtsSep_exists_finset_doubleCoset_cover_of_separable
-- name    : GlobalTheory.FinPtsSep.exists_finset_doubleCoset_cover_of_separable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:05:32.847652+00:00
-- url     : https://prove2.me/theorems/5687baa0-96fc-5640-887e-3081be290c9d
-- title:
--   Fin Pts Sep: exists finset double Coset cover of separable
-- statement:
--   The Fin Pts Sep construction uses the exists finset double Coset cover of separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCosetsAndFixedPoints.lean#L99-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCosetsAndFixedPoints.lean#L99-L113

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_cc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacter
import Definitions.hex_7f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyFormGroupToPadicPointsComponent
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedConjClass
import Definitions.hex_e8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClassNumberCentraliserTorusSeparableStatement
import Definitions.hex_ee.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCosetsAndFixedPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FinPtsSep
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FinPtsSep.exists_finset_doubleCoset_cover_of_separable : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ),
    IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) K' f' → ∀ (β : G.Cˣ) (y₀ : grp G β),
    (minpoly G.F (((y₀ : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).Separable →
    (minpoly G.F (((y₀ : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).natDegree = G.n →
    ∃ R : Finset (Gr G 1), ∀ h : Gr G 1, f' (h⁻¹ * toP1 G β y₀ * h) ≠ 0 →
      ∃ c : Gr G 1, c * toP1 G β y₀ = toP1 G β y₀ * c ∧ ∃ r ∈ R, ∃ k ∈ K', h = c * r * k := by sorry
