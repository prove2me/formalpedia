-- Prove2me | Theorems.hex_bc.hex_33.Thm_CompanionTheory_D_gk_RF_PE_span_phi
-- name    : CompanionTheory.D.gk.RF.PE.span_phi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:17:42.222044+00:00
-- url     : https://prove2.me/theorems/bc330ace-ddc4-5297-93c0-f9151d340716
-- title:
--   PE: span phi
-- statement:
--   The PE construction uses the span phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean#L62-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/LogBallEstimates.lean#L62-L83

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

theorem CompanionTheory.D.gk.RF.PE.span_phi (hs : ∀ v (a : I.E), I.φ v (star a) = star (I.φ v a)) :
    Submodule.span ℝ (Set.range fun k => fun v => I.φ v (integralBasis I.E k)) = ⊤ := by sorry
