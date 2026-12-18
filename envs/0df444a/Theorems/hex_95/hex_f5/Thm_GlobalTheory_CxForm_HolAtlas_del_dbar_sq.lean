-- Prove2me | Theorems.hex_95.hex_f5.Thm_GlobalTheory_CxForm_HolAtlas_del_dbar_sq
-- name    : GlobalTheory.CxForm.HolAtlas.del_dbar_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:18:46.072165+00:00
-- url     : https://prove2.me/theorems/95f537f3-3257-5094-9aec-c4ed4d78f1d5
-- title:
--   Hol Atlas: del dbar sq
-- statement:
--   The Hol Atlas construction uses the del dbar sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/DifferentiableAtDirD.lean#L452-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/DifferentiableAtDirD.lean#L452-L462

import Mathlib
import Definitions.hex_39.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLeibnizOfCommute
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormOneAddMulSmul
import Definitions.hex_cb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcFormLocFormChernFormula
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarAdditiveComplexLinearOne
import Definitions.hex_93.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmooth
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormPullbackHolomorphic
import Definitions.hex_7f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarCommPullbackOfSmoothDelDbar
import Definitions.hex_ee.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesFormType
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_b6.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CupPair
import Definitions.hex_eb.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DifferentiableAtDirD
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
open GlobalTheory.GoodMetric (coordVec)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.CxForm
open GlobalTheory.CxForm.HolAtlas
variable {M M' M'' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M''] {n n' n'' : ℕ}
  (A : HolAtlas M n) (A' : HolAtlas M' n') (A'' : HolAtlas M'' n'')
variable {A}

theorem GlobalTheory.CxForm.HolAtlas.del_dbar_sq {α : A.Fld} (hα : A.IsForm α) :
    A.del (A.del α) = 0 ∧ A.dbar (A.dbar α) = 0 ∧ A.del (A.dbar α) + A.dbar (A.del α) = 0 := by sorry
