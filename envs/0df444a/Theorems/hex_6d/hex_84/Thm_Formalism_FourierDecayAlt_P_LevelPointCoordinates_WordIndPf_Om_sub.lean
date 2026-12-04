-- Prove2me | Theorems.hex_6d.hex_84.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_Om_sub
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.Om_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:23:13.130858+00:00
-- url     : https://prove2.me/theorems/6d8430a9-69f5-57e1-ad68-b94d0c0b7da8
-- title:
--   Word Ind Pf: Om sub
-- statement:
--   The Word Ind Pf construction uses the Om sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/BasePointSmoothAndMem.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/BasePointSmoothAndMem.lean#L37-L39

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
variable {k r j : ℕ} {hj : j + 1 ≤ r} {Dm : Set (Q.Mx k r)} {γ : B.Mat k (r - (j + 1))}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.Om_sub {q : ℂ × (Fin j → Fin j → ℂ)} (hq : q ∈ Om k r j hj Dm γ) :
    q.1 ≠ 0 ∧ (Matrix.of q.2).det ≠ 0 ∧ x0 k r j hj (Matrix.of q.2) q.1 γ ∈ Dm := by sorry
