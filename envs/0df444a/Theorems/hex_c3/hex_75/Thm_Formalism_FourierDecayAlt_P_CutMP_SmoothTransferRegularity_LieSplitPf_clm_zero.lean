-- Prove2me | Theorems.hex_c3.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_clm_zero
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.clm_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:23:53.007479+00:00
-- url     : https://prove2.me/theorems/c375564e-b45d-50d3-a7ea-112ce550ee14
-- title:
--   Lie Split Pf: clm zero
-- statement:
--   The Lie Split Pf construction uses the clm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L22-L28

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.clm_zero (X : PI.Mx k r) (L : PI.Mx k r →L[ℝ] ℂ) (c : ℂ)
    (h : ∀ t : ℝ, L (NormedSpace.exp ((t : ℂ) • X)) = c) : L X = 0 := by sorry
