-- Prove2me | Theorems.hex_5a.hex_5c.Thm_GlobalTheory_Published_GreenModel_hom_of_isIrr
-- name    : GlobalTheory.Published.GreenModel.hom_of_isIrr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:52:39.244849+00:00
-- url     : https://prove2.me/theorems/5a5c03ec-a5b6-55bb-84aa-8aff5c39def5
-- title:
--   Green Model: hom of is Irr
-- statement:
--   The Green Model construction uses the hom of is Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsEigenvalueGLOneEqCuspidalLabelGen.lean#L20-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsEigenvalueGLOneEqCuspidalLabelGen.lean#L20-L47

import Mathlib
import Definitions.hex_e6.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Scalar
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_11.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsEigenvalueGLOneEqCuspidalLabelGen_dec3bbb779c6c330
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.GreenModel
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq GlobalTheory.GLq.Model CategoryTheory

theorem GlobalTheory.Published.GreenModel.hom_of_isIrr {G : Type} [Group G] [Fintype G] (hG : ∀ x y : G, x * y = y * x) {χ : G → ℂ}
    (h : IsIrr χ) : ∃ φ : G →* ℂ, ∀ x, χ x = φ x := by sorry
