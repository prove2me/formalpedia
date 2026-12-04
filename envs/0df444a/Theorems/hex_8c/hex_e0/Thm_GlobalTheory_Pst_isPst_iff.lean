-- Prove2me | Theorems.hex_8c.hex_e0.Thm_GlobalTheory_Pst_isPst_iff
-- name    : GlobalTheory.Pst.isPst_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:50.383153+00:00
-- url     : https://prove2.me/theorems/8ce0aa7b-1ed3-5148-873a-454d65f5a8b9
-- title:
--   Pst: is Pst iff
-- statement:
--   The Pst construction uses the is Pst iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqOfPowEqOneOfNormSubLt.lean#L378-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqOfPowEqOneOfNormSubLt.lean#L378-L385

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
  (V : Type) [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable {LL V}
variable {K : FinExt l} (ρ : Representation LL ↥(GK K) V)
variable [FiniteDimensional ℚ_[l] V]

theorem GlobalTheory.Pst.isPst_iff : IsPst P ρ ↔ FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) ∧
    finrank ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) = finrank ℚ_[l] V := by sorry
