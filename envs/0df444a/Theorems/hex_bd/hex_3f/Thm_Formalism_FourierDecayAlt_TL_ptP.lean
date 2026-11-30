-- Prove2me | Theorems.hex_bd.hex_3f.Thm_Formalism_FourierDecayAlt_TL_ptP
-- name    : Formalism.FourierDecayAlt.TL.ptP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:05:30.09148+00:00
-- url     : https://prove2.me/theorems/bd3fa60d-8073-5830-b578-cd174135ea4b
-- title:
--   TL: pt P
-- statement:
--   The TL construction uses the pt P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasicLift.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasicLift.lean#L113-L125

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Finset Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A]
variable {r : ℕ}

theorem Formalism.FourierDecayAlt.TL.ptP (L : LevelData A r) (Y : ℂ) : PT r (fun s => L.Ar (Y + s)) 1 ∧ PT r (fun s => L.Br (Y + s)) 0 := by sorry
