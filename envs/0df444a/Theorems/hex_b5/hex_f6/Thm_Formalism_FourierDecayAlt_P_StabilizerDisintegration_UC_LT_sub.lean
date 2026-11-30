-- Prove2me | Theorems.hex_b5.hex_f6.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_LT_sub
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.LT_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:16:36.711904+00:00
-- url     : https://prove2.me/theorems/b5f682bd-45be-5be8-b4a1-c6134f94d35a
-- title:
--   UC: LT sub
-- statement:
--   The UC construction uses the LT sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L33-L35

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.LT_sub {r : ℕ} {L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hL : L ∈ C2.LTset (r + 1)) :
    L.submatrix Fin.castSucc Fin.castSucc ∈ C2.LTset r := by sorry
