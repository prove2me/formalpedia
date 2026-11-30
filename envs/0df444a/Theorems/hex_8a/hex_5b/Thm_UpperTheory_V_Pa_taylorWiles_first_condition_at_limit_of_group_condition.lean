-- Prove2me | Theorems.hex_8a.hex_5b.Thm_UpperTheory_V_Pa_taylorWiles_first_condition_at_limit_of_group_condition
-- name    : UpperTheory.V.Pa.taylorWiles_first_condition_at_limit_of_group_condition
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:26:04.461456+00:00
-- url     : https://prove2.me/theorems/8a5bf69d-af60-50cb-9af0-e507819fd9e6
-- title:
--   Pa: taylor Wiles first condition at limit of group condition
-- statement:
--   The Pa construction uses the taylor Wiles first condition at limit of group condition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/TaylorWilesFirstConditionAtLimitOfGroupCondition.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/TaylorWilesFirstConditionAtLimitOfGroupCondition.lean#L19-L41

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_6f.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_LcOfAdic
import Definitions.hex_5b.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_RhoHom
import Definitions.hex_5e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AmFin
import Definitions.hex_28.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_TaylorWilesFirstConditionAtLimitOfGroupCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.taylorWiles_first_condition_at_limit_of_group_condition :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (Λ : Lim T) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (D0 : ℕ), T.B1 k D0 → FirstSelmerCardBoundAtAllLevels Λ.h k D0 := by sorry
