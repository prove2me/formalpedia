-- Prove2me | Theorems.hex_75.hex_c5.Thm_P2M_RH_Formalism_MainNotions_N_Ks_mono_1c922fbd68a031a6
-- name    : P2M_RH_Formalism_MainNotions_N_Ks_mono_1c922fbd68a031a6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:34.513234+00:00
-- url     : https://prove2.me/theorems/75c5769a-0430-5933-8e88-a7c5dd99358b
-- title:
--   P2 M RH Formalism Main Notions N Ks mono 1c922fbd68a031a6: P2 M RH Formalism Main Notions N Ks mono 1c922fbd68a031a6
-- statement:
--   The P2 M RH Formalism Main Notions N Ks mono 1c922fbd68a031a6 construction uses the P2 M RH Formalism Main Notions N Ks mono 1c922fbd68a031a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/KsMono.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/KsMono.lean#L13-L20

import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_KsMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
variable {l : ℕ} [Fact l.Prime]

theorem P2M_RH_Formalism_MainNotions_N_Ks_mono_1c922fbd68a031a6 (K : FinExt l) {s s' : ℕ} (h : s ≤ s') : Ks K s ≤ Ks K s' := by sorry

alias «Formalism».«MainNotions».«N».«Ks_mono» := P2M_RH_Formalism_MainNotions_N_Ks_mono_1c922fbd68a031a6
