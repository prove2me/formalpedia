-- Prove2me | Theorems.hex_bd.hex_4d.Thm_P2M_Formalism_FourierDecayAlt_P_MAx2_R2_gg_ne__02afaf7b6aa0
-- name    : P2M_Formalism_FourierDecayAlt_P_MAx2_R2_gg_ne__02afaf7b6aa0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:40:10.691555+00:00
-- url     : https://prove2.me/theorems/bd4d8b37-2795-5759-90af-97e4adb8726b
-- title:
--   P2 M Formalism Fourier Decay Alt P MAx2 R2 gg ne  02afaf7b6aa0: P2 M Formalism Fourier Decay Alt P MAx2 R2 gg ne  02afaf7b6aa0
-- statement:
--   The P2 M Formalism Fourier Decay Alt P MAx2 R2 gg ne  02afaf7b6aa0 construction uses the P2 M Formalism Fourier Decay Alt P MAx2 R2 gg ne  02afaf7b6aa0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean#L73-L74

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}

theorem P2M_Formalism_FourierDecayAlt_P_MAx2_R2_gg_ne__02afaf7b6aa0 (q : Qp 0 τ) : q.1.2 * conj q.1.2 - τ ≠ 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«MAx2».«R2».«gg_ne'» := P2M_Formalism_FourierDecayAlt_P_MAx2_R2_gg_ne__02afaf7b6aa0
