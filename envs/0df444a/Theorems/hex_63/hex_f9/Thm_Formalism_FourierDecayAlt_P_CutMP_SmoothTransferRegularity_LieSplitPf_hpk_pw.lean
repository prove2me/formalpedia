-- Prove2me | Theorems.hex_63.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_hpk_pw
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.hpk_pw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:24:01.085545+00:00
-- url     : https://prove2.me/theorems/63f982a9-10d0-5ec5-9b9c-bd908985124d
-- title:
--   Lie Split Pf: hpk pw
-- statement:
--   The Lie Split Pf construction uses the hpk pw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L157-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L157-L165

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.hpk_pw : Formalism.QuantumDeterminants.Hpk k r * Matrix.diagonal (pw k r) = Matrix.diagonal (pw k r) * Formalism.QuantumDeterminants.Hpk k r := by sorry
