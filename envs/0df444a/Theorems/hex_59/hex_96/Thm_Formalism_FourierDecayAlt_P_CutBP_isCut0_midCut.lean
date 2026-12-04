-- Prove2me | Theorems.hex_59.hex_96.Thm_Formalism_FourierDecayAlt_P_CutBP_isCut0_midCut
-- name    : Formalism.FourierDecayAlt.P.CutBP.isCut0_midCut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:32:08.307484+00:00
-- url     : https://prove2.me/theorems/5996fded-0f22-5f7a-a433-b5469f27778a
-- title:
--   Cut BP: is Cut0 mid Cut
-- statement:
--   The Cut BP construction uses the is Cut0 mid Cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPol.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPol.lean#L11-L18

import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.isCut0_midCut {χ' χ : ℝ → ℝ} (h' : C6.IsCut0 χ') (h : C6.IsCut0 χ) : C6.IsCut0 (midCut χ' χ) := by sorry
