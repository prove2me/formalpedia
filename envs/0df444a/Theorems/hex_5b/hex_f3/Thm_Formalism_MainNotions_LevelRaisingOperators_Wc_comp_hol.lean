-- Prove2me | Theorems.hex_5b.hex_f3.Thm_Formalism_MainNotions_LevelRaisingOperators_Wc_comp_hol
-- name    : Formalism.MainNotions.LevelRaisingOperators.Wc_comp_hol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:25:13.42288+00:00
-- url     : https://prove2.me/theorems/5bf3be90-8422-424e-9733-5beb43ca1af6
-- title:
--   Level Raising Operators: Wc comp hol
-- statement:
--   The Level Raising Operators construction uses the Wc comp hol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L973-L981
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L973-L981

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
variable {m : ℕ}

theorem Formalism.MainNotions.LevelRaisingOperators.Wc_comp_hol {g : ℂ → ℂ} {g' : ℂ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ}
    (hg : HasDerivAt g g' (f x)) (hf : DifferentiableAt ℝ f x) (u w : Fin m → ℂ) (s : ℂ) :
    Wc u w s (fderiv ℝ (fun y => g (f y)) x) = g' * Wc u w s (fderiv ℝ f x) := by sorry
