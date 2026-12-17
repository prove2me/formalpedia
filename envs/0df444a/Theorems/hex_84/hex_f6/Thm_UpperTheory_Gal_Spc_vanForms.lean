-- Prove2me | Theorems.hex_84.hex_f6.Thm_UpperTheory_Gal_Spc_vanForms
-- name    : UpperTheory.Gal.Spc.vanForms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:52.779997+00:00
-- url     : https://prove2.me/theorems/84f60e8a-67fa-5b47-8621-b3e7bd9d036d
-- title:
--   Spc: van Forms
-- statement:
--   The Spc construction uses the van Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/VanForms.lean#L127-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/VanForms.lean#L127-L191

import Mathlib
import Definitions.hex_9a.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_TypeSlice
import Definitions.hex_4a.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_OrbZero
import Definitions.hex_da.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCentralizerComm
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Definitions.hex_85.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_VanForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Polynomial GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCx GlobalTheory.LKDef GlobalTheory.LKCount
  GlobalTheory.LKCount.OrbKProd GlobalTheory.BCT UpperTheory.Gal.LocalSmoothExtension
open scoped TensorProduct Classical
open UpperTheory.Gal.Spc

theorem UpperTheory.Gal.Spc.vanForms :
    UpperTheory.Gal.Spc.VanForms := by sorry
