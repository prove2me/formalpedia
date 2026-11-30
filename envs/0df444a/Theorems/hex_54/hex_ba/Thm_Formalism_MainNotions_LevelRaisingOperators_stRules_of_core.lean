-- Prove2me | Theorems.hex_54.hex_ba.Thm_Formalism_MainNotions_LevelRaisingOperators_stRules_of_core
-- name    : Formalism.MainNotions.LevelRaisingOperators.stRules_of_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:52:13.449149+00:00
-- url     : https://prove2.me/theorems/54ba148c-d652-5bfd-ad90-662dfc80e458
-- title:
--   Level Raising Operators: st Rules of core
-- statement:
--   The Level Raising Operators construction uses the st Rules of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1511-L1615
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1511-L1615

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Base E} {r : ℕ}
open Formalism.FourierDecayAlt.R

theorem Formalism.MainNotions.LevelRaisingOperators.stRules_of_core (C : Ctx B r) (h : (Fin (r + 1) → ℂ) → E →L[ℂ] E)
    (SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E) (H : RulesHyp C h SS) :
    Formalism.MainNotions.S.UnitaryLevelOperators.stRules C h SS := by sorry
