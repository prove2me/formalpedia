-- Prove2me | Theorems.hex_7c.hex_ec.Thm_Formalism_MainNotions_RamifiedCoefficientChains_v_pow_nat
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.v_pow_nat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:56:53.854974+00:00
-- url     : https://prove2.me/theorems/7cecbcd7-0a9f-50e3-87cb-375332d41bc7
-- title:
--   Ramified Coefficient Chains: v pow nat
-- statement:
--   The Ramified Coefficient Chains construction uses the v pow nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsPosConstLagrangeCondition.lean#L20-L21

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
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

theorem Formalism.MainNotions.RamifiedCoefficientChains.v_pow_nat {p : ℕ} (hvp : v (p : LL) = 1) (k : ℕ) : v ((p : LL) ^ k) = ((k : ℕ) : WithTop ℚ) := by sorry
