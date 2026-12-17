-- Prove2me | Theorems.hex_bb.hex_86.Thm_P2M_GlobalTheory_VdmPolar_apolar_zero_left__598b1561e625
-- name    : P2M_GlobalTheory_VdmPolar_apolar_zero_left__598b1561e625
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:26.889776+00:00
-- url     : https://prove2.me/theorems/bb8688ce-ba28-5f7e-97d8-0715ca69d023
-- title:
--   P2 M Global Theory Vdm Polar apolar zero left  598b1561e625: P2 M Global Theory Vdm Polar apolar zero left  598b1561e625
-- statement:
--   The P2 M Global Theory Vdm Polar apolar zero left  598b1561e625 construction uses the P2 M Global Theory Vdm Polar apolar zero left  598b1561e625 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDensitySymmetric.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDensitySymmetric.lean#L52-L53

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeBoundaryTermSumIdentity
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSecondDerivativeStatement
import Definitions.hex_64.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDensitySymmetric
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_82.hex_53.Thm_P2M_GlobalTheory_VdmApolarPair_apolar_zero_left__7a4cbd7c87ec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VdmPolar
open MvPolynomial GlobalTheory.FlagFormDeg
variable {U : Type} [Fintype U]

theorem P2M_GlobalTheory_VdmPolar_apolar_zero_left__598b1561e625 (Q : MvPolynomial U ℝ) : apolar 0 Q = 0 := by sorry

alias «GlobalTheory».«VdmPolar».«apolar_zero_left'» := P2M_GlobalTheory_VdmPolar_apolar_zero_left__598b1561e625
