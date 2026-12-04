-- Prove2me | Theorems.hex_5d.hex_90.Thm_Formalism_FourierDecayAlt_P_MAx3_R_let_weight
-- name    : Formalism.FourierDecayAlt.P.MAx3.R.let_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:53:16.213339+00:00
-- url     : https://prove2.me/theorems/5d90ad4b-50a5-51a8-b050-8f748a2e27e2
-- title:
--   R: let weight
-- statement:
--   The R construction uses the let weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsAdmissibleSplittingCharPairMulTwist.lean#L5916-L5977
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsAdmissibleSplittingCharPairMulTwist.lean#L5916-L5977

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.MAx3.R.let_weight (x0R q0R : ℝ → ℝ) (L Y H : ℝ) (hL2 : 2 < L) (v : List (Letter ℂ S)) (la : Letter ℂ S)
    (e e' : Ix S) (he : ∀ x, x ≠ la.intersection_update_fsHerm_neg_one → e x = e' x) (hea : e la.intersection_update_fsHerm_neg_one = 0) (he'a : e' la.intersection_update_fsHerm_neg_one ≠ 0)
    (hnd : (v.map Letter.intersection_update_fsHerm_neg_one).Nodup) (hla : la ∈ v)
    (hpos : ∀ b ∈ v, 0 < x0R b.pt.re ∧ 0 < x0R (b.pt.re + 1) ∧ 0 < q0R b.pt.re)
    (hord : v.Pairwise fun b c => L ≤ b.pt.re - c.pt.re) (hfarY : ∀ b ∈ v, L ≤ Y - b.pt.re)
    (hlen : (v.length : ℝ) ≤ L) (hY0 : 0 < x0R Y) (hY1 : 0 < x0R (Y + 1)) (hqY : 0 < q0R Y)
    (hH : q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1)) ≤ H * (q0R Y / (x0R Y * x0R (Y + 1)))) (hH0 : 0 ≤ H) :
    csR x0R q0R v e * (x0R Y * phR v e Y) ≤
      csR x0R q0R v e' * (q0R Y * psR v Y) / (x0R (Y + 1) * phR v e' (Y + 1)) * (Real.exp 8 * H) := by sorry
