-- Prove2me | Theorems.hex_ba.hex_a8.Thm_GlobalTheory_Published_LanglandsSumTests_isL_char
-- name    : GlobalTheory.Published.LanglandsSumTests.isL_char
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:13:01.364155+00:00
-- url     : https://prove2.me/theorems/baa842ff-5a3c-5262-b1c0-a493cff51c1a
-- title:
--   Langlands Sum Tests: is L char
-- statement:
--   The Langlands Sum Tests construction uses the is L char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NonemptyEquivParIndZero.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NonemptyEquivParIndZero.lean#L50-L53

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

theorem GlobalTheory.Published.LanglandsSumTests.isL_char {y : IrrGL k} (hy : y.IsCusp) (hχ : IsSmoothChar χ) (e : y = IrrGL.ofChar χ hχ) :
    IsL {Segment.single y hy} (detRep (Fin 1) χ) := by sorry
