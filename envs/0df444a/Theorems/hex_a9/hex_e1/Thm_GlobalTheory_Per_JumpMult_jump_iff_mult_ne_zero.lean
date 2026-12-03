-- Prove2me | Theorems.hex_a9.hex_e1.Thm_GlobalTheory_Per_JumpMult_jump_iff_mult_ne_zero
-- name    : GlobalTheory.Per.JumpMult.jump_iff_mult_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:56:33.44515+00:00
-- url     : https://prove2.me/theorems/a9e172b5-1afd-5040-8527-ec26fbb60b88
-- title:
--   Jump Mult: jump iff mult ne zero
-- statement:
--   The Jump Mult construction uses the jump iff mult ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpIffMultNeZero.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpIffMultNeZero.lean#L57-L60

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_d1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpIffMultNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.JumpMult

theorem GlobalTheory.Per.JumpMult.jump_iff_mult_ne_zero : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K LL : FinExt l) (V : Type) [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V] [FiniteDimensional ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (a : ℤ), FiniteDimensional ↥LL.1 ↥(FildR (P.PD K) ρ τ a) ∧ 0 ≤ multV (P.PD K) ρ τ a ∧ (IsJumpV (P.PD K) ρ τ a ↔ multV (P.PD K) ρ τ a ≠ 0) := by sorry
