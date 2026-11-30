-- Prove2me | Theorems.hex_81.hex_22.Thm_Formalism_MainNotions_N_Ln03_Pf_three_g_le_parameter_bound
-- name    : Formalism.MainNotions.N.Ln03.Pf.three_g_le_parameter_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:10:28.58867+00:00
-- url     : https://prove2.me/theorems/8122b925-7422-4687-a9d8-3a54e275a6b2
-- title:
--   Pf: three g le parameter bound
-- statement:
--   The Pf construction uses the three g le parameter bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfArcChoices.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfArcChoices.lean#L21-L26

import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_56.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfArcChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.MainNotions.WachCoordinates

theorem Formalism.MainNotions.N.Ln03.Pf.three_g_le_parameter_bound {l : ℕ} (hl : 2 ≤ l) {G S η h : ℕ} (hg : gPar G S η ≤ h) :
    3 * gPar G S η ≤ (l - 1) * Formalism.ExponentWindows.E.parM l h (gPar G S η) := by sorry
