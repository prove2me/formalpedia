-- Prove2me | Theorems.hex_cb.hex_43.Thm_Formalism_MainNotions_LemmaBAlt_X_mul_pderiv_monomial_bis
-- name    : Formalism.MainNotions.LemmaBAlt.X_mul_pderiv_monomial_bis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:14:40.985021+00:00
-- url     : https://prove2.me/theorems/cb436d76-19e8-52a6-adb6-c69c0be83bb5
-- title:
--   Lemma BAlt: X mul pderiv monomial bis
-- statement:
--   The Lemma BAlt construction uses the X mul pderiv monomial bis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L821-L828
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L821-L828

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
variable {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.X_mul_pderiv_monomial_bis {R σ : Type*} [CommRing R] (v : σ) (m : σ →₀ ℕ) (c : R) :
    X v * pderiv v (monomial m c) = monomial m ((m v : R) * c) := by sorry
