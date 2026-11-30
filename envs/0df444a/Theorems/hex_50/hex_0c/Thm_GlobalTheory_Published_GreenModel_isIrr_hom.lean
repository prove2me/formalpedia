-- Prove2me | Theorems.hex_50.hex_0c.Thm_GlobalTheory_Published_GreenModel_isIrr_hom
-- name    : GlobalTheory.Published.GreenModel.isIrr_hom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:46:24.729382+00:00
-- url     : https://prove2.me/theorems/500cb568-3c0f-58ac-a18a-65cec5fa48a8
-- title:
--   Green Model: is Irr hom
-- statement:
--   The Green Model construction uses the is Irr hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsEigenvalueGLOneEqCuspidalLabelGen.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsEigenvalueGLOneEqCuspidalLabelGen.lean#L11-L18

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
open Polynomial CategoryTheory

theorem GlobalTheory.Published.GreenModel.isIrr_hom {G : Type} [Group G] [Fintype G] (φ : G →* ℂ) :
    _root_.GlobalTheory.GLq.IsIrr (fun x => φ x) := by sorry
