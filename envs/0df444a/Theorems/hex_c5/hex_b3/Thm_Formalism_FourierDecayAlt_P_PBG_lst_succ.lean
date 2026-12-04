-- Prove2me | Theorems.hex_c5.hex_b3.Thm_Formalism_FourierDecayAlt_P_PBG_lst_succ
-- name    : Formalism.FourierDecayAlt.P.PBG.lst_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:43:57.87388+00:00
-- url     : https://prove2.me/theorems/c5b31678-410f-5f15-8ee4-dbbbdf81a332
-- title:
--   PBG: lst succ
-- statement:
--   The PBG construction uses the lst succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGDegW.lean#L242-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGDegW.lean#L242-L260

import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.PBG.lst_succ (K : ℕ) (a : Fin K) (y : Fin K → ℝ) (t : ℝ) :
    Lst K ((a : ℕ) + 1) (Function.update y a t) = t :: Lst K a y := by sorry
