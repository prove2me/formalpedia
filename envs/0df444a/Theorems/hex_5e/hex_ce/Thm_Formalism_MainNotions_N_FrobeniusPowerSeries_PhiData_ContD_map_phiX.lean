-- Prove2me | Theorems.hex_5e.hex_ce.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_map_phiX
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_map_phiX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:50.328674+00:00
-- url     : https://prove2.me/theorems/5ece96d8-33e8-4c44-9e5d-2663f5e595f6
-- title:
--   Phi Data: Cont D map phi X
-- statement:
--   The Phi Data construction uses the Cont D map phi X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L211-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L211-L213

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_map_phiX :
    (P.φ X).map (IsLocalRing.residue O) = (P.u * X ^ l).map (IsLocalRing.residue O) := by sorry
