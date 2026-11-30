-- Prove2me | Theorems.hex_8d.hex_f5.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_coe_poly
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.coe_poly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:59:57.108141+00:00
-- url     : https://prove2.me/theorems/8df5566b-0ff2-5c65-ac50-123c8dbe914d
-- title:
--   Weier D: coe poly
-- statement:
--   The Weier D construction uses the coe poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/CoeffEqZeroOfSumEqZero.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/CoeffEqZeroOfSumEqZero.lean#L30-L34

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Definitions.hex_77.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_EqZeroOfForallMemCoeffFiltration
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD
open PowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.WeierD.coe_poly {D : ℕ} (a : Fin D → O) :
    ((poly a : Polynomial O) : O⟦X⟧) = ∑ i : Fin D, C (a i) * X ^ (i : ℕ) := by sorry
