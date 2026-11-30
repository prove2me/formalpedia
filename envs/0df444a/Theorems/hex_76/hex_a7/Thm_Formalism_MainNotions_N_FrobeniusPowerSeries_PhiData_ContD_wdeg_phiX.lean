-- Prove2me | Theorems.hex_76.hex_a7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_wdeg_phiX
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_wdeg_phiX
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:27:47.549708+00:00
-- url     : https://prove2.me/theorems/76a7ce3d-8315-4108-a5b8-1a65b55588f9
-- title:
--   Phi Data: Cont D wdeg phi X
-- statement:
--   The Phi Data construction uses the Cont D wdeg phi X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L221-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L221-L234

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
omit hϖ

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_wdeg_phiX : 1 ≤ wdeg (P.φ X) := by sorry
