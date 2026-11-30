-- Prove2me | Theorems.hex_a7.hex_77.Thm_BaseChangeColon_intNumL_perm
-- name    : BaseChangeColon.intNumL_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:47:51.492157+00:00
-- url     : https://prove2.me/theorems/a777aa84-3af3-57c2-9e86-1aec350a6aaf
-- title:
--   Base Change Colon: int Num L perm
-- statement:
--   The Base Change Colon construction uses the int Num L perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntersectionNumbersPermInvariant.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntersectionNumbersPermInvariant.lean#L19-L23

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_01.hex_f6.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntersectionNumbersPermInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num

theorem BaseChangeColon.intNumL_perm (F : Type) [Field F] (K : Type) [DecidableEq K] (ι : K → Type)
    (V : Ideal (MRing ι F)) (l l' : List (K → ℤ)) (h : l.Perm l') :
    intNumL F V l = intNumL F V l' := by sorry
