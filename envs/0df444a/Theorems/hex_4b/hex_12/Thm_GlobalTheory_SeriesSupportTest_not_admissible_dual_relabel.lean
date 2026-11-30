-- Prove2me | Theorems.hex_4b.hex_12.Thm_GlobalTheory_SeriesSupportTest_not_admissible_dual_relabel
-- name    : GlobalTheory.SeriesSupportTest.not_admissible_dual_relabel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:00:02.605929+00:00
-- url     : https://prove2.me/theorems/4b12e92c-2f36-5a37-9950-c6c191f9c45b
-- title:
--   Series Support Test: not admissible dual relabel
-- statement:
--   The Series Support Test construction uses the not admissible dual relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotAdmissibleWithAmbientTop.lean#L446-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotAdmissibleWithAmbientTop.lean#L446-L456

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotFiniteIntegralClosure
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesSupportTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial

theorem GlobalTheory.SeriesSupportTest.not_admissible_dual_relabel (D : D7) (h : adm3 D) (μ j) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (σ : D.ntypes.Par) (F) (hF : F ∈ D.ntypes.MtPar μ j σ) (h0 : F ≠ 0) (k : Fin 2) (v : D.nd.PlG k)
    (hl : IsLabel D k (D.ntypes.labPar k σ v))
    (hm : dualLab D k (D.ntypes.labPar k σ v) ≠ D.ntypes.labPar k σ v) :
    (rel D (dualRel D)).what₂ = D.what₂ ∧ (rel D (dualRel D)).ntypes.e0 = D.ntypes.e0 ∧
      ¬ adm3 (rel D (dualRel D)) := by sorry
