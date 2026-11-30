-- Prove2me | Theorems.hex_a8.hex_4d.Thm_Formalism_MainNotions_J_log_cond_le
-- name    : Formalism.MainNotions.J.log_cond_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:45:49.168633+00:00
-- url     : https://prove2.me/theorems/a84d3278-0a9e-5b91-965a-6ff4b7eb8b1f
-- title:
--   J: log cond le
-- statement:
--   The J construction uses the log cond le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/FamilyAuxiliaryPrimeSize.lean#L89-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/FamilyAuxiliaryPrimeSize.lean#L89-L114

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_10.hex_05.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_LogEightBound_ProgTwo
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.log_cond_le {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) : Real.log (LevelStarExponents.condE D : ℝ) ≤
    Real.log 4 + 2 * (2 + 8 * L.sc.eps + L.sc.eps / 100) * Real.log L.sc.x + 2 * L.sc.x ^ (L.sc.eps / 5 + L.sc.eps / 100) := by sorry
