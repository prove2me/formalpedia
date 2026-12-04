-- Prove2me | Theorems.hex_70.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_middleBlock_mulVec_basisVec_eq_zero
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.middleBlock_mulVec_basisVec_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:23:54.397489+00:00
-- url     : https://prove2.me/theorems/702b3709-0da1-5cad-8aeb-6a7716c1d4bd
-- title:
--   Lie Split Pf: middle Block mul Vec basis Vec eq zero
-- statement:
--   The Lie Split Pf construction uses the middle Block mul Vec basis Vec eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L207-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L207-L210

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.middleBlock_mulVec_basisVec_eq_zero (X : PI.Mx k r) (l : Fin (2 * r + k + 1)) (hl : ¬(r ≤ l.val ∧ l.val ≤ r + k)) :
    aP X *ᵥ Formalism.QuantumDeterminants.bvec l = 0 := by sorry
