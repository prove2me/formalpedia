-- Prove2me | Theorems.hex_9f.hex_d3.Thm_P2M_GlobalTheory_GLGen_single_neg__c941bd857b82
-- name    : P2M_GlobalTheory_GLGen_single_neg__c941bd857b82
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:55:36.031715+00:00
-- url     : https://prove2.me/theorems/9fd3ad7f-07db-5548-b714-81611aa8f153
-- title:
--   P2 M Global Theory GLGen single neg  c941bd857b82: P2 M Global Theory GLGen single neg  c941bd857b82
-- statement:
--   The P2 M Global Theory GLGen single neg  c941bd857b82 construction uses the P2 M Global Theory GLGen single neg  c941bd857b82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SpecialLinearGeneratedByTransvections.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SpecialLinearGeneratedByTransvections.lean#L15-L16

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_1a.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_GlGeneratedTransvectionsDiag
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpecialLinearGeneratedByTransvections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLGen
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}

theorem P2M_GlobalTheory_GLGen_single_neg__c941bd857b82 (x y : Fin n) (a : R) : single x y (-a) = -single x y a := by sorry

alias «GlobalTheory».«GLGen».«single_neg'» := P2M_GlobalTheory_GLGen_single_neg__c941bd857b82
