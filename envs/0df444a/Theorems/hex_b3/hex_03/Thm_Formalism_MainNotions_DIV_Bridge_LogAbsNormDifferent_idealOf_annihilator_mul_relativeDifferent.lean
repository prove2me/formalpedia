-- Prove2me | Theorems.hex_b3.hex_03.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_idealOf_annihilator_mul_relativeDifferent
-- name    : Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.idealOf_annihilator_mul_relativeDifferent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:57:13.797583+00:00
-- url     : https://prove2.me/theorems/b3033800-ac30-55f1-b5ef-009e2df586d5
-- title:
--   Log Abs Norm Different: ideal Of annihilator mul relative Different
-- statement:
--   The Log Abs Norm Different construction uses the ideal Of annihilator mul relative Different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/AnnihilatorMulRelativeDifferent.lean#L124-L126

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

theorem Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.idealOf_annihilator_mul_relativeDifferent (D : D7) (τ : D.what₂.Tau) :
    idOf D τ (D.host.AA0 * ddEK D) = IsLocalization.coeSubmodule D.what₂.LL (JJ D τ) := by sorry
