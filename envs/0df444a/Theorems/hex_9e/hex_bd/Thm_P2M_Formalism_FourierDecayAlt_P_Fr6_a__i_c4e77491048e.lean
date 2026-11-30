-- Prove2me | Theorems.hex_9e.hex_bd.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_a__i_c4e77491048e
-- name    : P2M_Formalism_FourierDecayAlt_P_Fr6_a__i_c4e77491048e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:33:04.179423+00:00
-- url     : https://prove2.me/theorems/9ebd774d-c5da-4d83-8406-4d27ddce3bfb
-- title:
--   P2 M Formalism Fourier Decay Alt P Fr6 a  i c4e77491048e: P2 M Formalism Fourier Decay Alt P Fr6 a  i c4e77491048e
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Fr6 a  i c4e77491048e construction uses the P2 M Formalism Fourier Decay Alt P Fr6 a  i c4e77491048e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L278-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L278-L282

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)

theorem P2M_Formalism_FourierDecayAlt_P_Fr6_a__i_c4e77491048e : L.ζ * L.ζbi * L.GG * (L.ζb * L.ζi * L.GGi) = 1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Fr6».«a_κi» := P2M_Formalism_FourierDecayAlt_P_Fr6_a__i_c4e77491048e
