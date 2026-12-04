-- Prove2me | Theorems.hex_80.hex_95.Thm_GlobalTheory_Core_One_corankOne_isEquivalence_nonzeroGram_terms
-- name    : GlobalTheory.Core.One.corankOne_isEquivalence_nonzeroGram_terms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:49.645725+00:00
-- url     : https://prove2.me/theorems/809572d8-0b2c-5b23-9d51-22a172462395
-- title:
--   One: corank One is Equivalence nonzero Gram terms
-- statement:
--   The One construction uses the corank One is Equivalence nonzero Gram terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CorankOneIsEquivalenceNonzeroGramTerms.lean#L12-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CorankOneIsEquivalenceNonzeroGramTerms.lean#L12-L68

import Mathlib
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_45.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CorankOneIsEquivalenceNonzeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna Formalism.L2.SG.Pf.MainEqLoc Formalism.L2.SG.Pf.MainEqFam GlobalTheory.SnFam GlobalTheory.Core.One
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.One
open Formalism.L2.SG.NGCut.CorankRelation

theorem GlobalTheory.Core.One.corankOne_isEquivalence_nonzeroGram_terms : CorankOneIsEquivalenceOnRow := by sorry
