-- Prove2me | Theorems.hex_c4.hex_e5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_v_prod
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.v_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:36:42.090956+00:00
-- url     : https://prove2.me/theorems/c4e5e084-27b1-5ad7-aa18-f243137feb0b
-- title:
--   Ramified Coefficient Chains: v prod
-- statement:
--   The Ramified Coefficient Chains construction uses the v prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L57-L66

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] (v : AddValuation LL (WithTop ℚ))

theorem Formalism.MainNotions.RamifiedCoefficientChains.v_prod (S : Finset ℤ) (f : ℤ → O) (k : ℤ → ℕ)
    (h : ∀ b ∈ S, v (algebraMap O LL (f b)) = ((k b : ℕ) : WithTop ℚ)) :
    v (algebraMap O LL (∏ b ∈ S, f b)) = ((∑ b ∈ S, k b : ℕ) : WithTop ℚ) := by sorry
