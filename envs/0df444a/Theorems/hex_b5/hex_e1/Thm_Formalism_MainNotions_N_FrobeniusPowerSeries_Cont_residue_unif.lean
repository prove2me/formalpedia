-- Prove2me | Theorems.hex_b5.hex_e1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_residue_unif
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.Cont.residue_unif
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:27:46.087206+00:00
-- url     : https://prove2.me/theorems/b5e1111d-86d2-583b-ab02-150f1ab529cd
-- title:
--   Cont: residue unif
-- statement:
--   The Cont construction uses the residue unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/MemPairOfMemSingle.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/MemPairOfMemSingle.lean#L65-L66

import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration
import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.Cont.residue_unif {ϖ : O} (hϖ : Irreducible ϖ) : IsLocalRing.residue O ϖ = 0 := by sorry
