-- Prove2me | Theorems.hex_4d.hex_2e.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_annihilator_mul_relative_different
-- name    : Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.annihilator_mul_relative_different
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:17:34.87828+00:00
-- url     : https://prove2.me/theorems/4d2e94bc-f1d6-53c2-ba26-30c4fdb552aa
-- title:
--   Log Abs Norm Different: annihilator mul relative different
-- statement:
--   The Log Abs Norm Different construction uses the annihilator mul relative different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L17-L25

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

theorem Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.annihilator_mul_relative_different (D : D7) : D.host.AA0 * ddEK D =
    ((D.host.conj • D.host.𝔟 : Ideal (𝓞 D.host.E)) :
      FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by sorry
