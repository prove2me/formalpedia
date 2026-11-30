-- Prove2me | Theorems.hex_5f.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBM_isLocPt_one
-- name    : Formalism.FourierDecayAlt.P.PBM.isLocPt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:59.36855+00:00
-- url     : https://prove2.me/theorems/5f8c88c0-5182-5399-a59e-98f6ad1f2692
-- title:
--   PBM: is Loc Pt one
-- statement:
--   The PBM construction uses the is Loc Pt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactCoefficientAppend.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactCoefficientAppend.lean#L19-L25

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_41.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactCoefficientAppend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.PBJ
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBM.isLocPt_one {ζ : ℂ} (hζ : ζ ≠ 0) : D.IsLocPt [(1, ζ)] (0 + 1) := by sorry
