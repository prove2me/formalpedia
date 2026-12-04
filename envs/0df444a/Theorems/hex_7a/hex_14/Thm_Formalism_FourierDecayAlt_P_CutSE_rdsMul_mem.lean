-- Prove2me | Theorems.hex_7a.hex_14.Thm_Formalism_FourierDecayAlt_P_CutSE_rdsMul_mem
-- name    : Formalism.FourierDecayAlt.P.CutSE.rdsMul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:29:10.518267+00:00
-- url     : https://prove2.me/theorems/7a143393-1015-50d6-bb41-89e9fe5710ea
-- title:
--   Cut SE: rds Mul mem
-- statement:
--   The Cut SE construction uses the rds Mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSFund.lean#L124-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSFund.lean#L124-L143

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
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.rdsMul_mem (a : (Fin r → ℂ) → ℝ) (b : ℂ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (Δ : RadSp k r z z' π π') :
    (fun c g => ((a c * b (zetaL k r z z' (Fin.last r) g) : ℝ) : ℂ) • (Δ : Fn k r (Wq →L[ℂ] Wp)) c g) ∈
      RadSp k r z z' π π' := by sorry
