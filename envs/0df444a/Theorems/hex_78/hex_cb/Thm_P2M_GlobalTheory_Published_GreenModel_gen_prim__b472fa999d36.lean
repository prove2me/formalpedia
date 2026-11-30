-- Prove2me | Theorems.hex_78.hex_cb.Thm_P2M_GlobalTheory_Published_GreenModel_gen_prim__b472fa999d36
-- name    : P2M_GlobalTheory_Published_GreenModel_gen_prim__b472fa999d36
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:18:10.055802+00:00
-- url     : https://prove2.me/theorems/78cb9c36-5f57-4821-85d2-fc1929bc6801
-- title:
--   P2 M Global Theory Published Green Model gen prim  b472fa999d36: P2 M Global Theory Published Green Model gen prim  b472fa999d36
-- statement:
--   The P2 M Global Theory Published Green Model gen prim  b472fa999d36 construction uses the P2 M Global Theory Published Green Model gen prim  b472fa999d36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsEigenvalueGLOneEqCuspidalLabelGen.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsEigenvalueGLOneEqCuspidalLabelGen.lean#L89-L90

import Mathlib
import Definitions.hex_e6.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Scalar
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_11.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsEigenvalueGLOneEqCuspidalLabelGen_dec3bbb779c6c330
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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

theorem P2M_GlobalTheory_Published_GreenModel_gen_prim__b472fa999d36 (L : LabelDatum g) : IsPrimitiveRoot (L.gen 1) (g ^ 1 - 1) := by sorry

alias «GlobalTheory».«Published».«GreenModel».«gen_prim'» := P2M_GlobalTheory_Published_GreenModel_gen_prim__b472fa999d36
