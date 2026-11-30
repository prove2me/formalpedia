-- Prove2me | Theorems.hex_5d.hex_38.Thm_CompanionTheory_D_gk_RF_PE_mem_of_perp_perp
-- name    : CompanionTheory.D.gk.RF.PE.mem_of_perp_perp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:20:23.109375+00:00
-- url     : https://prove2.me/theorems/5d383f1d-285a-4b54-9ed2-b47ec7cefbfe
-- title:
--   PE: mem of perp perp
-- statement:
--   The PE construction uses the mem of perp perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean#L143-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean#L143-L158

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
variable (I : AutInst)

theorem CompanionTheory.D.gk.RF.PE.mem_of_perp_perp {n : ℕ} (ε : Fin n → Bool) (S : Submodule ℂ (Fin n → ℂ)) {x : Fin n → ℂ}
    (hx : ∀ b ∈ perp (Formalism.REAL.Jm ε) S, hf (Formalism.REAL.Jm ε) x b = 0) : x ∈ S := by sorry
