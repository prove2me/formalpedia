-- Prove2me | Theorems.hex_5d.hex_ab.Thm_Formalism_MainNotions_LevelRaisingOperators_level_rules_base_context_of_known
-- name    : Formalism.MainNotions.LevelRaisingOperators.level_rules_base_context_of_known
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:18:28.098573+00:00
-- url     : https://prove2.me/theorems/5dabb69b-4d6c-513c-94b7-4a0152f753e0
-- title:
--   Level Raising Operators: level rules base context of known
-- statement:
--   The Level Raising Operators construction uses the level rules base context of known property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1750-L1754
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LevelRaisingOperators.lean#L1750-L1754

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
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR Formalism.MainNotions.S.TopsChoicePartA

theorem Formalism.MainNotions.LevelRaisingOperators.level_rules_base_context_of_known (Lt : Lev) (u u' : Fin (Lt.k0 + 1) → ℝ) (I : Set ℝ) (hr : Lt.r + 0 = Lt.r)
    (R : ℂ → Matrix (Fin 2) (Fin 2) (Lt.down Lt.r 0 hr).POp) (h : (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom)
    (SS : Fin Lt.k0 → (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom) (hS : Lt.Std) (K : RulesOpen Lt h SS) :
    Formalism.MainNotions.S.UnitaryLevelOperators.stRules (ctx0 Lt u u' I hr R) (pullZ h) (fun l => pullZ (SS l)) := by sorry
