-- Prove2me | Theorems.hex_a9.hex_2a.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_divl_smul
-- name    : Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.divl_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:44:44.253764+00:00
-- url     : https://prove2.me/theorems/a92ab335-b33b-588f-bc89-6b89a43fd5b1
-- title:
--   Maximal Ideal Congruence: divl smul
-- statement:
--   The Maximal Ideal Congruence construction uses the divl smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L280-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L280-L283

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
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
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}

theorem Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.divl_smul {l : ℕ} (hl : 0 < l) (ν : σ →₀ ℕ) :
    (l • ν).mapRange (fun n => n / l) (Nat.zero_div l) = ν := by sorry
