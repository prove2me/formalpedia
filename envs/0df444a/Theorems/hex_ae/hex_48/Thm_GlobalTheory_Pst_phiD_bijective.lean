-- Prove2me | Theorems.hex_ae.hex_48.Thm_GlobalTheory_Pst_phiD_bijective
-- name    : GlobalTheory.Pst.phiD_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:46:40.585714+00:00
-- url     : https://prove2.me/theorems/ae48f451-c2b2-5733-8861-8310bc498115
-- title:
--   Pst: phi D bijective
-- statement:
--   The Pst construction uses the phi D bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqOfPowEqOneOfNormSubLt.lean#L394-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqOfPowEqOneOfNormSubLt.lean#L394-L418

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
variable {P ρ}
omit [FiniteDimensional ℚ_[l] V]

theorem GlobalTheory.Pst.phiD_bijective [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)] : Function.Bijective (phiD P ρ) := by sorry
