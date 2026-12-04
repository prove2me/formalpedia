-- Prove2me | Theorems.hex_b7.hex_aa.Thm_P2M_Formalism_FourierDecayAlt_P_JCTx2_bcWeight_nonneg__651e5d566309
-- name    : P2M_Formalism_FourierDecayAlt_P_JCTx2_bcWeight_nonneg__651e5d566309
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:15:45.113228+00:00
-- url     : https://prove2.me/theorems/b7aa1beb-6d94-553b-9b52-8dba646866f8
-- title:
--   P2 M Formalism Fourier Decay Alt P JCTx2 bc Weight nonneg  651e5d566309: P2 M Formalism Fourier Decay Alt P JCTx2 bc Weight nonneg  651e5d566309
-- statement:
--   The P2 M Formalism Fourier Decay Alt P JCTx2 bc Weight nonneg  651e5d566309 construction uses the P2 M Formalism Fourier Decay Alt P JCTx2 bc Weight nonneg  651e5d566309 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BetaCutoffLimit.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BetaCutoffLimit.lean#L51-L56

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_JCTx2_bcWeight_nonneg__651e5d566309 (T T' : ℝ) (q : (Fin r → ℂ) × ℂ) : 0 ≤ bcWeight k r T T' q := by sorry

alias «Formalism».«FourierDecayAlt».«P».«JCTx2».«bcWeight_nonneg'» := P2M_Formalism_FourierDecayAlt_P_JCTx2_bcWeight_nonneg__651e5d566309
