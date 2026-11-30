-- Prove2me | Theorems.hex_97.hex_cb.Thm_CompanionTheory_D_gk_RF_continuous_uMat
-- name    : CompanionTheory.D.gk.RF.continuous_uMat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:30:51.239459+00:00
-- url     : https://prove2.me/theorems/97cb2e62-ef47-5409-a3a1-1dd1dc594f4d
-- title:
--   RF: continuous u Mat
-- statement:
--   The RF construction uses the continuous u Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/RealParabolicDecomposition.lean#L56-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/RealParabolicDecomposition.lean#L56-L56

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

theorem CompanionTheory.D.gk.RF.continuous_uMat {ε : Fin n → Bool} : Continuous (uMat : UJ ε → _) := by sorry
