-- Prove2me | Theorems.hex_82.hex_53.Thm_P2M_GlobalTheory_VdmApolarPair_apolar_zero_left__7a4cbd7c87ec
-- name    : P2M_GlobalTheory_VdmApolarPair_apolar_zero_left__7a4cbd7c87ec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:38:17.260482+00:00
-- url     : https://prove2.me/theorems/82534393-6341-57a6-91ac-971a97e3dcc3
-- title:
--   P2 M Global Theory Vdm Apolar Pair apolar zero left  7a4cbd7c87ec: P2 M Global Theory Vdm Apolar Pair apolar zero left  7a4cbd7c87ec
-- statement:
--   The P2 M Global Theory Vdm Apolar Pair apolar zero left  7a4cbd7c87ec construction uses the P2 M Global Theory Vdm Apolar Pair apolar zero left  7a4cbd7c87ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeSecondDerivative.lean#L203-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeSecondDerivative.lean#L203-L204

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeLaplacianVanishesStatement
import Definitions.hex_07.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSecondDerivative
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
noncomputable section
open GlobalTheory GlobalTheory.VdmApolarPair
open MvPolynomial
variable (r : ℕ)

theorem P2M_GlobalTheory_VdmApolarPair_apolar_zero_left__7a4cbd7c87ec (Q : MvPolynomial (Option (Fin r)) ℝ) : apolar 0 Q = 0 := by sorry

alias «GlobalTheory».«VdmApolarPair».«apolar_zero_left'» := P2M_GlobalTheory_VdmApolarPair_apolar_zero_left__7a4cbd7c87ec
