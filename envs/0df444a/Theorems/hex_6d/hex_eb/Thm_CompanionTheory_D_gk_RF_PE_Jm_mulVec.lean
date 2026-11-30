-- Prove2me | Theorems.hex_6d.hex_eb.Thm_CompanionTheory_D_gk_RF_PE_Jm_mulVec
-- name    : CompanionTheory.D.gk.RF.PE.Jm_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:20:17.349742+00:00
-- url     : https://prove2.me/theorems/6deb23eb-3d2d-47c7-a197-41bf97f37a76
-- title:
--   PE: Jm mul Vec
-- statement:
--   The PE construction uses the Jm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean#L140-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean#L140-L141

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

theorem CompanionTheory.D.gk.RF.PE.Jm_mulVec {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℂ) (i : Fin n) :
    (Formalism.REAL.Jm ε *ᵥ x) i = (if ε i then 1 else -1) * x i := by sorry
