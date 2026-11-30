-- Prove2me | Theorems.hex_80.hex_0b.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_canonical_Psi_eq_zero
-- name    : Formalism.MainNotions.LemmaBAlt.gl_action_canonical_Psi_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:14:57.40003+00:00
-- url     : https://prove2.me/theorems/800bc7cb-442d-5a1e-9db9-d4b55d401693
-- title:
--   Lemma BAlt: gl action canonical Psi eq zero
-- statement:
--   The Lemma BAlt construction uses the gl action canonical Psi eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L806-L813
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L806-L813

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
variable {R : Type*} [CommRing R] {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.gl_action_canonical_Psi_eq_zero {B : Fin N → ℕ} (Pa : PPath n N LL B) (a b : Fin n) (hab : a < b) :
    glAct R LL Set.univ a b (Psi R Pa.mu (Ican Pa.mu)) = 0 := by sorry
