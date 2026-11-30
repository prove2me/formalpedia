-- Prove2me | Theorems.hex_a1.hex_ed.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_log_absNorm_bbar
-- name    : Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.log_absNorm_bbar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:17:34.349124+00:00
-- url     : https://prove2.me/theorems/a1ed231f-5203-5ac4-a085-bb255f93d8d5
-- title:
--   Log Abs Norm Different: log abs Norm bbar
-- statement:
--   The Log Abs Norm Different construction uses the log abs Norm bbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L90-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L90-L119

import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.log_absNorm_bbar (D : D7) :
    Real.log (Ideal.absNorm (D.host.conj • D.host.𝔟)) / (Module.finrank ℚ D.host.E : ℝ) =
      (Real.log D.host.rdE - Real.log (D.host.d : ℝ) / 2) / 2 := by sorry
