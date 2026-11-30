-- Prove2me | Theorems.hex_87.hex_46.Thm_UpperTheory_V_Alg_M_std_holds
-- name    : UpperTheory.V.Alg.M.std_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:35:47.40905+00:00
-- url     : https://prove2.me/theorems/87462e3f-501a-570b-a75f-1e965adc08b8
-- title:
--   M: std holds
-- statement:
--   The M construction uses the std holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/GrEqRange.lean#L83-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/GrEqRange.lean#L83-L128

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_e5.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_GrEqRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M

theorem UpperTheory.V.Alg.M.std_holds :
    ∀ (B A : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [CommRing A] [Algebra B A] (k : ℕ)
      (N : Fin k → Submodule B A), (∀ i, (N i).FG) → Std (reesGr N) := by sorry
