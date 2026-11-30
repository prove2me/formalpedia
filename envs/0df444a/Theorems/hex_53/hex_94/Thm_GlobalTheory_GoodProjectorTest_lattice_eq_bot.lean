-- Prove2me | Theorems.hex_53.hex_94.Thm_GlobalTheory_GoodProjectorTest_lattice_eq_bot
-- name    : GlobalTheory.GoodProjectorTest.lattice_eq_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:15:48.682015+00:00
-- url     : https://prove2.me/theorems/5394d011-03b7-5a7c-944b-c73c9c32a6b5
-- title:
--   Good Projector Test: lattice eq bot
-- statement:
--   The Good Projector Test construction uses the lattice eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotFiniteIntegralClosure.lean#L78-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotFiniteIntegralClosure.lean#L78-L91

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotFiniteIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodProjectorTest
open Formalism.BasicNotions Formalism.MainNotions

theorem GlobalTheory.GoodProjectorTest.lattice_eq_bot {V : Type} [AddCommGroup V] [Module ℂ V] (MM : AddSubgroup V)
    (hs : ∀ a : ℂ, IsIntegral ℤ a → ∀ x ∈ MM, a • x ∈ MM) (hfg : Module.Finite ℤ MM) : MM = ⊥ := by sorry
