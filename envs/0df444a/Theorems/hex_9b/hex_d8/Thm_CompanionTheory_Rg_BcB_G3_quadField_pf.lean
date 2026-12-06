-- Prove2me | Theorems.hex_9b.hex_d8.Thm_CompanionTheory_Rg_BcB_G3_quadField_pf
-- name    : CompanionTheory.Rg.BcB.G3.quadField_pf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T21:06:26.846597+00:00
-- url     : https://prove2.me/theorems/9bd85186-85db-56d3-b5aa-a097ce35fe9b
-- title:
--   G3: quad Field pf
-- statement:
--   The G3 construction uses the quad Field pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PQuadField.lean#L47-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PQuadField.lean#L47-L93

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_8b.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NegOneNotSqSqrtTwo
import Definitions.hex_cc.hex_3c.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PQuadField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3
open QuadFieldP QuadraticAlgebra

theorem CompanionTheory.Rg.BcB.G3.quadField_pf : QuadField := by sorry
