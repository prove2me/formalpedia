-- Prove2me | Theorems.hex_c4.hex_96.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_isOpen_Om
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.isOpen_Om
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:22:42.597536+00:00
-- url     : https://prove2.me/theorems/c4960700-abe7-541b-b730-a7dabc9bd190
-- title:
--   Word Ind Pf: is Open Om
-- statement:
--   The Word Ind Pf construction uses the is Open Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/BasePointSmoothAndMem.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/BasePointSmoothAndMem.lean#L34-L35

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.isOpen_Om (hX : BasePointSmoothAndMem) (hγ : γ ∈ B.GV k (r - (j + 1))) (hDm : IsOpen Dm) : IsOpen (Om k r j hj Dm γ) := by sorry
