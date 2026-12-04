-- Prove2me | Theorems.hex_79.hex_e3.Thm_GlobalTheory_HatNF_MirrorLift_cramer_poly
-- name    : GlobalTheory.HatNF.MirrorLift.cramer_poly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:12:05.172667+00:00
-- url     : https://prove2.me/theorems/79e3b72f-3b28-5fbc-9456-cdefac2ecf9c
-- title:
--   Mirror Lift: cramer poly
-- statement:
--   The Mirror Lift construction uses the cramer poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolynomialLiftDualOperatorCombination.lean#L139-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolynomialLiftDualOperatorCombination.lean#L139-L146

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_b1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperatorStatement
import Definitions.hex_90.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetConjugateTopCoefficientStatement
import Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinorStatement
import Definitions.hex_53.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeibnizDetFrameMatrixMatrixUnitStatement
import Definitions.hex_93.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RightOperatorDualMemOfInfiniteStatement
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDualMatrixFrameFvecStatement
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombination
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ)

theorem GlobalTheory.HatNF.MirrorLift.cramer_poly (a : Fin (r + 1 + (r + k))) (j : Fin (r + 1)) :
    U.IsPolyDeg (r + 1) (fun g => (Zhat k r z z' g).cramer (lam z g a) j) := by sorry
