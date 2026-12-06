-- Prove2me | Theorems.hex_98.hex_0b.Thm_GlobalTheory_T_integral_cocycle_of_generator_and_fixing
-- name    : GlobalTheory.T.integral_cocycle_of_generator_and_fixing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:34:15.608779+00:00
-- url     : https://prove2.me/theorems/980b7fb8-0bf7-5ad0-b8d5-7db91deea45a
-- title:
--   T: integral cocycle of generator and fixing
-- statement:
--   The T construction uses the integral cocycle of generator and fixing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralCocycleOfGeneratorAndFixingStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralCocycleOfGeneratorAndFixingStatement.lean#L11-L12

import Mathlib
import Definitions.hex_ff.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralCocycleOfGeneratorAndFixing
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_3c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralCocycleOfGeneratorAndFixingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_cocycle_of_generator_and_fixing : ∀ (LT : LocTheory) (l : ℕ) [Fact l.Prime] (AI : LocAinf l (LT l)), LocTied l (LT l) AI → ∀ (K : FinExt l) (s : ℕ), Lev l s → ∀ (e : ℕ) (g : GQ l), IsGen (LT l).χQ K s g → ∀ α ∈ Ks K s, ∀ b ∈ FilB (LT l) 0, (∀ h ∈ Hinf K, NearZ (LT l) (e + 1) ((LT l).actQdR h b - b)) → NearZ (LT l) (e + 1) (qB (LT l) ((logChi LT g : ℤ_[l]) : ℚ_[l]) * (oB (LT l) α * tD (LT l) ^ e) + (qB (LT l) (((LT l).χQ g ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * (LT l).actQdR g b - b)) → ∃ z : GQ l → ℚ_[l], (∀ σ ∈ Gj K s, ‖z σ‖ ≤ 1) ∧ ExpStar LT (Gj K s) e z (α) := by sorry
