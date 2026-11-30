-- Prove2me | Theorems.hex_5d.hex_da.Thm_CompanionTheory_D_gk_RF_PE_finite_bdd
-- name    : CompanionTheory.D.gk.RF.PE.finite_bdd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:30:09.989648+00:00
-- url     : https://prove2.me/theorems/5dda7b44-d726-48ac-8663-d294c52790d1
-- title:
--   PE: finite bdd
-- statement:
--   The PE construction uses the finite bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/HeightBoundSetup.lean#L55-L62

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)

theorem CompanionTheory.D.gk.RF.PE.finite_bdd (hs : ∀ v (a : I.E), I.φ v (star a) = star (I.φ v a)) (B : ℝ) :
    {x : I.E | IsIntegral ℤ x ∧ ∀ v, ‖I.φ v x‖ ≤ B}.Finite := by sorry
