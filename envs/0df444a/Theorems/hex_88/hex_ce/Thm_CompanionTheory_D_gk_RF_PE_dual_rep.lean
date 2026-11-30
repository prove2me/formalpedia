-- Prove2me | Theorems.hex_88.hex_ce.Thm_CompanionTheory_D_gk_RF_PE_dual_rep
-- name    : CompanionTheory.D.gk.RF.PE.dual_rep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:19:40.080375+00:00
-- url     : https://prove2.me/theorems/88ce9b40-a733-417d-9911-dc040b88c024
-- title:
--   PE: dual rep
-- statement:
--   The PE construction uses the dual rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean#L29-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean#L29-L58

import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_5b.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceCoveringDivisor
import Definitions.hex_94.hex_f1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogBallEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S

theorem CompanionTheory.D.gk.RF.PE.dual_rep (E : Type) [Field E] [NumberField E] (n : ℕ) : ∃ D : ℕ, 1 ≤ D ∧ ∀ g : (Fin n → 𝓞 E) →ₗ[ℤ] ℤ,
    ∃ c : Fin n → E, (∀ j, IsIntegral ℤ ((D : E) * c j)) ∧
      ∀ u, (g u : ℚ) = Algebra.trace ℚ E (c ⬝ᵥ fun j => (u j : E)) := by sorry
