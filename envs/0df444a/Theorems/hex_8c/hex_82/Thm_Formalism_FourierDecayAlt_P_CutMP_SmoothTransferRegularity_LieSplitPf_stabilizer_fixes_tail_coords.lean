-- Prove2me | Theorems.hex_8c.hex_82.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_stabilizer_fixes_tail_coords
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.stabilizer_fixes_tail_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:28:52.286804+00:00
-- url     : https://prove2.me/theorems/8c822606-809c-5cf9-832b-199a3b167dc5
-- title:
--   Lie Split Pf: stabilizer fixes tail coords
-- statement:
--   The Lie Split Pf construction uses the stabilizer fixes tail coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L86-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L86-L109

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.stabilizer_fixes_tail_coords {z : Fin (2 * r + k + 1) → ℂ} (hz : Formalism.QuantumDeterminants.inWb k r z) {s : PI.Mx k r}
    (hs : s ∈ Formalism.QuantumDeterminants.Sset k r z) (i : Fin (2 * r + k + 1)) (hi : r ≤ i.val) : (s *ᵥ z) i = z i := by sorry
