-- Prove2me | Theorems.hex_8f.hex_bb.Thm_GlobalTheory_Published_LanglandsSumTests_jhMult_parInd
-- name    : GlobalTheory.Published.LanglandsSumTests.jhMult_parInd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:12:31.401279+00:00
-- url     : https://prove2.me/theorems/8fbbcddc-07e8-53ab-a7f7-2e472ea662ec
-- title:
--   Langlands Sum Tests: jh Mult par Ind
-- statement:
--   The Langlands Sum Tests construction uses the jh Mult par Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NonemptyEquivParIndZero.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NonemptyEquivParIndZero.lean#L14-L32

import Mathlib
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
import Definitions.hex_cb.hex_40.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NonemptyEquivParIndZero_c8508f005ecf5534
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine Matrix
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LanglandsSumTests
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {χ : kˣ →* ℂˣ}

theorem GlobalTheory.Published.LanglandsSumTests.jhMult_parInd {η : kˣ →* ℂˣ} (hη : IsSmoothChar η) :
    jhMult (detRep (Fin 2) η) (parInd pts (ofChar (detLevi pts η))) = 1 ∧
      ¬ (parInd pts (ofChar (detLevi pts η))).IsIrreducible := by sorry
