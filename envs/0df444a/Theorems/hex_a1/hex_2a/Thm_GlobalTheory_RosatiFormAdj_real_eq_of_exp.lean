-- Prove2me | Theorems.hex_a1.hex_2a.Thm_GlobalTheory_RosatiFormAdj_real_eq_of_exp
-- name    : GlobalTheory.RosatiFormAdj.real_eq_of_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:27:35.594307+00:00
-- url     : https://prove2.me/theorems/a12ad7d9-3ad6-5998-b4b9-13211831d3e6
-- title:
--   Rosati Form Adj: real eq of exp
-- statement:
--   The Rosati Form Adj construction uses the real eq of exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiAdjointIffBiextensionPullbacksIsomorphic.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiAdjointIffBiextensionPullbacksIsomorphic.lean#L26-L39

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_b9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjoint
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundleIsoSymmetricBirigidifiedComplStatement
import Definitions.hex_bc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLinearLiftOfAbelianEndomorphismStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertFrameOfExponentialStatement
import Definitions.hex_2f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingDiagonalMumfordBundleStatement
import Definitions.hex_e5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAppellHumbertFormOfMumfordBundleLbIsoStatement
import Definitions.hex_7b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeLineBundleIsoOfAppellHumbertAdjointStatement
import Definitions.hex_80.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfInvNatSmulMemDiscreteSubmoduleStatement
import Definitions.hex_6d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullbackPairOfLambdaBundleIsoStatement
import Definitions.hex_40.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointIffBiextensionPullbacksIsomorphic
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.RosatiFormAdj

theorem GlobalTheory.RosatiFormAdj.real_eq_of_exp {p : ℤ} {r : ℝ}
    (h : ∀ n : ℕ, 0 < n → Complex.exp (-(2 * Real.pi * Complex.I) * (p : ℂ) / n) =
      Complex.exp (-(2 * Real.pi * Complex.I) * (r : ℂ) / n)) : (p : ℝ) = r := by sorry
