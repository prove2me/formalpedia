-- Prove2me | Theorems.hex_8e.hex_6f.Thm_Formalism_FourierDecayAlt_P_PBL_swap3
-- name    : Formalism.FourierDecayAlt.P.PBL.swap3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:55:34.98213+00:00
-- url     : https://prove2.me/theorems/8e6f8bc9-8e28-59e4-ad1b-ff23949993c1
-- title:
--   PBL: swap3
-- statement:
--   The PBL construction uses the swap3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L66-L70

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section

theorem Formalism.FourierDecayAlt.P.PBL.swap3 {α N : Type} [Fintype N] (Y : Finset α) (f : N → α → α → ℂ) :
    ∑ p ∈ Y, ∑ q ∈ Y, ∑ n, f n p q = ∑ n, ∑ p ∈ Y, ∑ q ∈ Y, f n p q := by sorry
