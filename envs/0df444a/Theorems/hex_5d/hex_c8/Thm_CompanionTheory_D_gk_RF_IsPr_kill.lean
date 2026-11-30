-- Prove2me | Theorems.hex_5d.hex_c8.Thm_CompanionTheory_D_gk_RF_IsPr_kill
-- name    : CompanionTheory.D.gk.RF.IsPr.kill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:30:06.205077+00:00
-- url     : https://prove2.me/theorems/5dc82b49-1298-5141-80c4-f2592180377a
-- title:
--   Is Pr: kill
-- statement:
--   The Is Pr construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/RealParabolicDecomposition.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/RealParabolicDecomposition.lean#L109-L113

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_f2.hex_73.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RealParabolicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped ComplexOrder
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.REAL
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} {W : Submodule ℂ (Fin n → ℂ)}

theorem CompanionTheory.D.gk.RF.IsPr.kill {p : Matrix (Fin n) (Fin n) ℂ} (hp : IsPr W p) {z : Fin n → ℂ} (hz : z ∈ perp J W) :
    p *ᵥ (J *ᵥ z) = 0 := by sorry
