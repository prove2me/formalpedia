-- Prove2me | Theorems.hex_b7.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_zeta_compact
-- name    : Formalism.FourierDecayAlt.P.CutSE.rds_zeta_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:26:40.236235+00:00
-- url     : https://prove2.me/theorems/b7d8f7df-757f-5b09-addd-aabab2d25a14
-- title:
--   Cut SE: rds zeta compact
-- statement:
--   The Cut SE construction uses the rds zeta compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSFund.lean#L21-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSFund.lean#L21-L74

import Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_43.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACHaarPos
import Definitions.hex_0d.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSFund
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]

theorem Formalism.FourierDecayAlt.P.CutSE.rds_zeta_compact (D : B.RealPlaceData k r Wp Wq) {Kz : Set ℂ} (hKz : IsCompact Kz)
    (hKzA : Kz ⊆ JCx2.rbO (Tz k r D.z) (Tz k r D.z')) :
    ∃ K' : Set (Mx k r), IsCompact K' ∧ K' ⊆ Qx5.Dp k r D.z D.z' ∧
      ∀ g ∈ Glev k r (Fin.last r), 0 < GGl k r D.z D.z' g → zetaL k r D.z D.z' (Fin.last r) g ∈ Kz → g ∈ K' := by sorry
