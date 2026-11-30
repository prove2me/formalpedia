-- Prove2me | Theorems.hex_5c.hex_b4.Thm_P2M_Formalism_FourierDecayAlt_P_Fr5_mem__b_4a242cf5d7ab
-- name    : P2M_Formalism_FourierDecayAlt_P_Fr5_mem__b_4a242cf5d7ab
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T20:59:23.645014+00:00
-- url     : https://prove2.me/theorems/5cb424a9-0bc9-451f-b9a1-b6f2ab32bc3a
-- title:
--   P2 M Formalism Fourier Decay Alt P Fr5 mem  b 4a242cf5d7ab: P2 M Formalism Fourier Decay Alt P Fr5 mem  b 4a242cf5d7ab
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Fr5 mem  b 4a242cf5d7ab construction uses the P2 M Formalism Fourier Decay Alt P Fr5 mem  b 4a242cf5d7ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FreeOf2OfFourEntries.lean#L192-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FreeOf2OfFourEntries.lean#L192-L193

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_2c.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QEFirstMulSecondEqSwap
import Definitions.hex_7a.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2OfFourEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr5
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_Fr5_mem__b_4a242cf5d7ab (L : LevelData A r) : L.ζb ∈ zfns L := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Fr5».«mem_ζb» := P2M_Formalism_FourierDecayAlt_P_Fr5_mem__b_4a242cf5d7ab
