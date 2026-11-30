-- Prove2me | Theorems.hex_bb.hex_f4.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_cpow
-- name    : Formalism.MainNotions.LevelRaisingOperators.LogD.cpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:02:30.49591+00:00
-- url     : https://prove2.me/theorems/bbf4f939-4702-4e21-ad68-e3f038db6a2d
-- title:
--   Log D: cpow
-- statement:
--   The Log D construction uses the cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L983-L989
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L983-L989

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

theorem Formalism.MainNotions.LevelRaisingOperators.LogD.cpow {u w : Fin m → ℂ} {s : ℂ} {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℂ} {κ : ℂ}
    (hf : LogD u w s f x κ) (hx : f x ∈ Complex.slitPlane) (t : ℂ) :
    Wc u w s (fderiv ℝ (fun y => f y ^ t) x) = t * κ * f x ^ t := by sorry
