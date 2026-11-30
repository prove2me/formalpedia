-- Prove2me | Theorems.hex_bc.hex_9c.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_JJ_ne_bot
-- name    : Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.JJ_ne_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:57:14.707474+00:00
-- url     : https://prove2.me/theorems/bc9c5e73-744e-56b7-8c97-42f4b4d4d82a
-- title:
--   Log Abs Norm Different: JJ ne bot
-- statement:
--   The Log Abs Norm Different construction uses the JJ ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L128-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L128-L140

import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne NumberField Formalism.FrobeniusOrbits
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent

theorem Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.JJ_ne_bot (D : D7) (τ : D.what₂.Tau) : JJ D τ ≠ ⊥ := by sorry
