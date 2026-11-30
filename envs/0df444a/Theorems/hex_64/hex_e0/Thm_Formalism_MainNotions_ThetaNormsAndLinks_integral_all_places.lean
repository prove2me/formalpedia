-- Prove2me | Theorems.hex_64.hex_e0.Thm_Formalism_MainNotions_ThetaNormsAndLinks_integral_all_places
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.integral_all_places
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:49:46.472021+00:00
-- url     : https://prove2.me/theorems/64e0fb59-f971-5d6d-91dd-257a79784e68
-- title:
--   Theta Norms And Links: integral all places
-- statement:
--   The Theta Norms And Links construction uses the integral all places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L466-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L466-L484

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM

theorem Formalism.MainNotions.ThetaNormsAndLinks.integral_all_places (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
    (h : AdditiveCharacterIntegrality D X ∧ ScalingIntegrality D X ∧ CrudeIntegrality D X ∧ ThetaLevelPrimeIntegrality D X) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (la : HeightOneSpectrum (𝓞 X.B.KO)) : Int4 X j h1 h2 la := by sorry
