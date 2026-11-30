-- Prove2me | Theorems.hex_67.hex_d1.Thm_Formalism_MainNotions_LemmaBAlt_commutator_contraction
-- name    : Formalism.MainNotions.LemmaBAlt.commutator_contraction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:12.157547+00:00
-- url     : https://prove2.me/theorems/67d13bd1-6ebf-5464-9be6-7117ec492ec5
-- title:
--   Lemma BAlt: commutator contraction
-- statement:
--   The Lemma BAlt construction uses the commutator contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L568-L581
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L568-L581

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.commutator_contraction (a b m : Fin n) :
    (exteriorWedge P b * exteriorContraction P a) * exteriorContraction P m - exteriorContraction P m * (exteriorWedge P b * exteriorContraction P a) = if m = b then -exteriorContraction P a else 0 := by sorry
