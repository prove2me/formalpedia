-- Prove2me | Theorems.hex_c4.hex_31.Thm_GlobalTheory_Published_GreenModel_unip_two
-- name    : GlobalTheory.Published.GreenModel.unip_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:31:00.481047+00:00
-- url     : https://prove2.me/theorems/c431d76a-38b0-5a7d-99ce-32e162547ef4
-- title:
--   Green Model: unip two
-- statement:
--   The Green Model construction uses the unip two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsEigenvalueGLOneEqCuspidalLabelGen.lean#L315-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsEigenvalueGLOneEqCuspidalLabelGen.lean#L315-L326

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
variable {g : ℕ} [hg : Fact g.Prime]

theorem GlobalTheory.Published.GreenModel.unip_two (x : Mt g 2) :
    (InPar 1 x ∧ tl 1 x = ((1 : Gn g 1) : Mt g 1) ∧ br 1 1 x = ((1 : Gn g 1) : Mt g 1)) ↔
      x 1 0 = 0 ∧ x 0 0 = 1 ∧ x 1 1 = 1 := by sorry
