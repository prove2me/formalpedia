-- Prove2me | Theorems.hex_6f.hex_5d.Thm_Formalism_MainNotions_LemmaBAlt_map_divided_power_monomial
-- name    : Formalism.MainNotions.LemmaBAlt.map_divided_power_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:16:17.15797+00:00
-- url     : https://prove2.me/theorems/6f5d4d25-6cc6-5c34-90a4-93fa205fd960
-- title:
--   Lemma BAlt: map divided power monomial
-- statement:
--   The Lemma BAlt construction uses the map divided power monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L413-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L413-L423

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

theorem Formalism.MainNotions.LemmaBAlt.map_divided_power_monomial {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {ι : Type*} [Fintype ι] {n : ℕ}
    (LL : Letters ι) (S : Set ι) (a b : Fin n) (k : ℕ) (m : ι × Fin n →₀ ℕ) :
    MvPolynomial.map φ (divPowMono R LL S a b k m) = divPowMono R' LL S a b k m := by sorry
