-- Prove2me | Theorems.hex_a4.hex_51.Thm_Formalism_FourierDecayAlt_TL_PT_coef
-- name    : Formalism.FourierDecayAlt.TL.PT.coef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:30:52.634071+00:00
-- url     : https://prove2.me/theorems/a4516dc9-8838-437d-bbca-bbbb9e8c5518
-- title:
--   PT: coef
-- statement:
--   The PT construction uses the coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasicLift.lean#L38-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasicLift.lean#L38-L57

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef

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

theorem Formalism.FourierDecayAlt.TL.PT.coef {d : ℕ} {f : ℂ → A} {c : A} (h : PT d f c) :
    ∃ a : Fin (d + 1) → A, a (Fin.last d) = c ∧ ∀ s, f s = ∑ j : Fin (d + 1), s ^ (j : ℕ) • a j := by sorry
