-- Prove2me | Theorems.hex_6f.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutBP_letters_of_admissible_word_are_points
-- name    : Formalism.FourierDecayAlt.P.CutBP.letters_of_admissible_word_are_points
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:46:21.987112+00:00
-- url     : https://prove2.me/theorems/6f4a0cb2-5c61-5902-8fc1-f3d893c3b6f7
-- title:
--   Cut BP: letters of admissible word are points
-- statement:
--   The Cut BP construction uses the letters of admissible word are points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimBdPf.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimBdPf.lean#L12-L20

import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.letters_of_admissible_word_are_points {P : M.Par} {l0 : ℕ} {Y : Finset ℝ} {w : List C.Letter} (hw : TBB.AdmW P l0 Y w) :
    ∀ l ∈ w, LetPt Y l.2 := by sorry
