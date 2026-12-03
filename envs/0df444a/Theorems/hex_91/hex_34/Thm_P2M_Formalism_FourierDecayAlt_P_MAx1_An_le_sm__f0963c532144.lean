-- Prove2me | Theorems.hex_91.hex_34.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_An_le_sm__f0963c532144
-- name    : P2M_Formalism_FourierDecayAlt_P_MAx1_An_le_sm__f0963c532144
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:54:43.891514+00:00
-- url     : https://prove2.me/theorems/9134a7d2-e67c-5182-9a6a-3d843cdcb6e5
-- title:
--   P2 M Formalism Fourier Decay Alt P MAx1 An le sm  f0963c532144: P2 M Formalism Fourier Decay Alt P MAx1 An le sm  f0963c532144
-- statement:
--   The P2 M Formalism Fourier Decay Alt P MAx1 An le sm  f0963c532144 construction uses the P2 M Formalism Fourier Decay Alt P MAx1 An le sm  f0963c532144 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5939-L5939
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5939-L5939

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem P2M_Formalism_FourierDecayAlt_P_MAx1_An_le_sm__f0963c532144 (n : ℕ∞) : (n : WithTop ℕ∞) ≤ sm := by sorry

alias «Formalism».«FourierDecayAlt».«P».«MAx1».«An».«le_sm'» := P2M_Formalism_FourierDecayAlt_P_MAx1_An_le_sm__f0963c532144
