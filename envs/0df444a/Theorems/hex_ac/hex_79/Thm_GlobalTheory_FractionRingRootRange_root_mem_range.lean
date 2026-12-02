-- Prove2me | Theorems.hex_ac.hex_79.Thm_GlobalTheory_FractionRingRootRange_root_mem_range
-- name    : GlobalTheory.FractionRingRootRange.root_mem_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:25:21.787666+00:00
-- url     : https://prove2.me/theorems/ac79f4df-2909-5cb0-b9f1-2f7ce1df63ee
-- title:
--   Fraction Ring Root Range: root mem range
-- statement:
--   The Fraction Ring Root Range construction uses the root mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRing.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRing.lean#L9-L31

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FractionRingRootRange

theorem GlobalTheory.FractionRingRootRange.root_mem_range {A B : Type} [CommRing A] [Nontrivial A] [CommRing B] [IsDomain B] [Algebra A B]
    (h : GlobalTheory.EtC.AIC A) (z : B) :
    ∀ (n : ℕ) (p : A[X]), p.natDegree = n → p.Monic → aeval z p = 0 → ∃ a : A, algebraMap A B a = z := by sorry
