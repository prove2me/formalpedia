-- Prove2me | Theorems.hex_d7.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_haar_pos
-- name    : Formalism.FourierDecayAlt.P.CutSE.rds_haar_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:29:09.319099+00:00
-- url     : https://prove2.me/theorems/d72bff9b-e7f2-5dd7-a78c-81d44a776eaa
-- title:
--   Cut SE: rds haar pos
-- statement:
--   The Cut SE construction uses the rds haar pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSFund.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSFund.lean#L76-L89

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

theorem Formalism.FourierDecayAlt.P.CutSE.rds_haar_pos {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) {g₀ : Mx k r}
    (hg₀ : g₀ ∈ Glev k r (Fin.last r)) {V : Set (Mt k r)} (hV : IsOpen V) (hgV : (g₀ : Mt k r) ∈ V) : 0 < μ V := by sorry
