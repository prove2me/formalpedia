-- Prove2me | Theorems.hex_c6.hex_64.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_cobd_eq
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.cobd_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:14:49.545887+00:00
-- url     : https://prove2.me/theorems/c6648daf-f90a-54e9-878e-0b30cd4193ab
-- title:
--   Zero Point Group Law: cobd eq
-- statement:
--   The Zero Point Group Law construction uses the cobd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L292-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L292-L295

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
variable (G : FGLaw C dd) {A : PS C 1 dd} {c : PS C 2 dd}

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.cobd_eq (X : PS C 1 dd) :
    cobd G.F X = ev (n := 2) ![G.F] X - ev (n := 2) ![pt C dd 0] X - ev (n := 2) ![pt C dd 1] X := by sorry
