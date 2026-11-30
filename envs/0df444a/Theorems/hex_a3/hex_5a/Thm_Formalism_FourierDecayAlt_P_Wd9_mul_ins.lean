-- Prove2me | Theorems.hex_a3.hex_5a.Thm_Formalism_FourierDecayAlt_P_Wd9_mul_ins
-- name    : Formalism.FourierDecayAlt.P.Wd9.mul_ins
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:48:02.439315+00:00
-- url     : https://prove2.me/theorems/a35abee5-6ab4-4c2b-86aa-036e00e51a09
-- title:
--   Wd9: mul ins
-- statement:
--   The Wd9 construction uses the mul ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DiagScalarCommuteOfEntries.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DiagScalarCommuteOfEntries.lean#L141-L143

import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_96.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondEmbedMulFirstEmbedApply
import Definitions.hex_18.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteOfEntries
import Theorems.hex_46.hex_fd.Thm_Formalism_FourierDecayAlt_P_Wd3_mul_ins

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd9
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd
variable {K A S : Type} [Field K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
  [Fintype S] [DecidableEq S]
local notation "JJ" => (Formalism.YangianSpanCharacter.T.J (SlopeTestRemainingChoices S A))

theorem Formalism.FourierDecayAlt.P.Wd9.mul_ins {a : S} {RR : SlopeTestRemainingChoices S A} (hR : FreeOf a RR) (M : M2 (SlopeTestRemainingChoices S A)) :
    RR * ins a M = ins a (d0 RR * M) := by sorry
