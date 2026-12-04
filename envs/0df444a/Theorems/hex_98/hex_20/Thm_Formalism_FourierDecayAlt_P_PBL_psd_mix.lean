-- Prove2me | Theorems.hex_98.hex_20.Thm_Formalism_FourierDecayAlt_P_PBL_psd_mix
-- name    : Formalism.FourierDecayAlt.P.PBL.psd_mix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:50:00.572878+00:00
-- url     : https://prove2.me/theorems/9820bdfc-44b0-5102-8980-5b9dc3344409
-- title:
--   PBL: psd mix
-- statement:
--   The PBL construction uses the psd mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L98-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L98-L124

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Theorems.hex_33.hex_d7.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_psd_mix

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

theorem Formalism.FourierDecayAlt.P.PBL.psd_mix {α N : Type} [Fintype N] {Y : Finset α} (A : N → α → α → ℂ) (θ : N → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hθ : ∀ n, 0 ≤ θ n) (hA : ∀ n, TB.PSDOn Y (A n)) :
    TB.PSDOn Y (fun p q => (M : ℂ) * ∑ n, (θ n : ℂ) * A n p q) := by sorry
