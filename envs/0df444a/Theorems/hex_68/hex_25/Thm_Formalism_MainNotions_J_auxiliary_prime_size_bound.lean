-- Prove2me | Theorems.hex_68.hex_25.Thm_Formalism_MainNotions_J_auxiliary_prime_size_bound
-- name    : Formalism.MainNotions.J.auxiliary_prime_size_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:00.779292+00:00
-- url     : https://prove2.me/theorems/68256b61-2441-41e2-83c2-7cf9ca2c4dc6
-- title:
--   J: auxiliary prime size bound
-- statement:
--   The J construction uses the auxiliary prime size bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/FamilyAuxiliaryPrimeSize.lean#L12-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/FamilyAuxiliaryPrimeSize.lean#L12-L44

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

theorem Formalism.MainNotions.J.auxiliary_prime_size_bound : ∃ C : ℝ, 0 < C ∧ ∀ (D : D7) (L : SizeData₂ D),
    Ideal.absNorm D.host.ccK ≤ AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D →
    C * Real.log ((AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D : ℕ) : ℝ) ^ 2 ≤ L.sc.L → AbsolutelyIrreducibleSpan.adm9 D L := by sorry
