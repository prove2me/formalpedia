-- Prove2me | Theorems.hex_a8.hex_f3.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_rules_uw
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.rules_uw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:23:11.20827+00:00
-- url     : https://prove2.me/theorems/a8f3f4ce-1e19-5b5f-afde-daf699ee4970
-- title:
--   Word Ind Pf: rules uw
-- statement:
--   The Word Ind Pf construction uses the rules uw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/BasePointSmoothAndMem.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/BasePointSmoothAndMem.lean#L66-L75

import Definitions.hex_77.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_DzFamilySmooth
import Definitions.hex_e4.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_BasePointSmoothAndMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.rules_uw (hR : RulesClosed) {k r j : ℕ} (hj : j + 1 ≤ r) {z z' : Fin (2 * r + k + 1) → ℂ}
    {Dm : Set (Q.Mx k r)} {Φ : Q.Mx k r → E} (hz : inWb k r z) (hz' : inWb k r z') (hDm : IsOpen Dm)
    (hDs : Dm ⊆ domJ k r j hj z z') (hΦ : RulesOn k r j hj z z' Dm Φ) (i : ℕ) (hi : i ≤ r) (hor : i = j ∨ i = j + 1) :
    ∀ (w : List C.Letter) (e : Wd.Ix (Fin w.length)), RulesOn k r j hj z z' Dm (D.uwG k r z z' Φ i hi w e) := by sorry
