-- Prove2me | Theorems.hex_ac.hex_f8.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_log_absNorm_map_gen
-- name    : Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.log_absNorm_map_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:12.331592+00:00
-- url     : https://prove2.me/theorems/acf882a0-a6b4-5a4e-bfa9-4d00a7b2b584
-- title:
--   Log Abs Norm Different: log abs Norm map gen
-- statement:
--   The Log Abs Norm Different construction uses the log abs Norm map gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L48-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L48-L66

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

theorem Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.log_absNorm_map_gen {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L)
    (I : Ideal (𝓞 K)) :
    Real.log (Ideal.absNorm (I.map (RingOfIntegers.mapRingHom f))) / (Module.finrank ℚ L : ℝ) =
      Real.log (Ideal.absNorm I) / (Module.finrank ℚ K : ℝ) := by sorry
