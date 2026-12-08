-- Prove2me | Theorems.hex_5e.hex_4c.Thm_GlobalTheory_WeilSumScalar_heisO_sum
-- name    : GlobalTheory.WeilSumScalar.heisO_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:43:36.601697+00:00
-- url     : https://prove2.me/theorems/5e4c41a8-a264-51d0-8fc2-19d70eba9689
-- title:
--   Weil Sum Scalar: heis O sum
-- statement:
--   The Weil Sum Scalar construction uses the heis O sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilRepOrthogonalSumEqUnitSmulProduct.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilRepOrthogonalSumEqUnitSmulProduct.lean#L38-L45

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionProductsSlicesOrthogonalDecompositiStatement
import Definitions.hex_9e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOneVariableKeepsThetaFunctionsStatement
import Definitions.hex_02.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOneVariablePreservesSqNormOrthogonalStatement
import Definitions.hex_4b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPair
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_e8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepOrthogonalSumEqUnitSmulProduct
import Theorems.hex_31.hex_f6.Thm_GlobalTheory_SplitScalar_heisO_sum
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.WeilSumScalar
variable {D : D7} {S A B T : HSp D} (o : OrthDec S A B)

theorem GlobalTheory.WeilSumScalar.heisO_sum (ψ : AddChar (AF D.host.F) ℂ) (w : WO S T) (f : WO S T → ℂ) (u : WO A T) (v : WO B T) :
    heisO ψ S T w f ((o.resS T).symm (u, v)) =
      ψ (symplOH A T u (o.resS T w).1) * ψ (symplOH B T v (o.resS T w).2) *
        f ((o.resS T).symm (u + (o.resS T w).1, v + (o.resS T w).2)) := by sorry
