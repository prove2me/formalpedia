-- Prove2me | Theorems.hex_a3.hex_2d.Thm_Formalism_FourierDecayAlt_P_PBM_norm_conjL_le
-- name    : Formalism.FourierDecayAlt.P.PBM.norm_conjL_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:49:09.287257+00:00
-- url     : https://prove2.me/theorems/a32d8ab1-18d6-50d1-a5a6-2fc9f9d93e6c
-- title:
--   PBM: norm conj L le
-- statement:
--   The PBM construction uses the norm conj L le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChiLIntegrable.lean#L128-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChiLIntegrable.lean#L128-L141

import Definitions.hex_3e.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiCStarMul
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_07.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]

theorem Formalism.FourierDecayAlt.P.PBM.norm_conjL_le (S : B.RealPlaceData k r Wp Wq) (h h' : Mt k r) (hh : Matrix.of h ∈ UWset k r S.z)
    (hh' : Matrix.of h' ∈ UWset k r S.z') (X : Wq →L[ℂ] Wp) : ‖conjL S h h' X‖ ≤ ‖X‖ := by sorry
