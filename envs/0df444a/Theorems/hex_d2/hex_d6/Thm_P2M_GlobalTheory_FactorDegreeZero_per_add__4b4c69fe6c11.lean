-- Prove2me | Theorems.hex_d2.hex_d6.Thm_P2M_GlobalTheory_FactorDegreeZero_per_add__4b4c69fe6c11
-- name    : P2M_GlobalTheory_FactorDegreeZero_per_add__4b4c69fe6c11
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:38:23.470989+00:00
-- url     : https://prove2.me/theorems/d2d67984-5696-4343-be31-87d17c913afd
-- title:
--   P2 M Global Theory Factor Degree Zero per add  4b4c69fe6c11: P2 M Global Theory Factor Degree Zero per add  4b4c69fe6c11
-- statement:
--   The P2 M Global Theory Factor Degree Zero per add  4b4c69fe6c11 construction uses the P2 M Global Theory Factor Degree Zero per add  4b4c69fe6c11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorOfAutomorphyLogarithm.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorOfAutomorphyLogarithm.lean#L16-L21

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvexStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierExponentialHolomorphicLocalStatement
import Definitions.hex_59.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocalStatement
import Definitions.hex_db.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicCocycleTranslationCoboundaryStatement
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FactorDegreeZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem P2M_GlobalTheory_FactorDegreeZero_per_add__4b4c69fe6c11 (t : Matrix (Fin g) (Fin g) ℂ) (x y : Fl g) :
    per t (x + y) = per t x + per t y := by sorry

alias «GlobalTheory».«FactorDegreeZero».«per_add'» := P2M_GlobalTheory_FactorDegreeZero_per_add__4b4c69fe6c11
