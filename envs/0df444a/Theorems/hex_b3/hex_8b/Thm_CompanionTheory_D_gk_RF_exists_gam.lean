-- Prove2me | Theorems.hex_b3.hex_8b.Thm_CompanionTheory_D_gk_RF_exists_gam
-- name    : CompanionTheory.D.gk.RF.exists_gam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:21:43.549359+00:00
-- url     : https://prove2.me/theorems/b38b3fc8-4bba-4a47-a5e5-64fef375ae27
-- title:
--   RF: exists gam
-- statement:
--   The RF construction uses the exists gam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L184-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/SecondOrderExpAtInfinitePlace.lean#L184-L216

import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_b1.hex_ad.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_SecondOrderExpAtInfinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable (I : AutInst)

theorem CompanionTheory.D.gk.RF.exists_gam (hT : Transp) (M c : ℕ) (hc : ∀ i j, IsIntegral ℤ (((c : I.E) • I.J) i j)) {d : ℕ}
    {w β : Fin d → Fin I.n → I.E} (hw : ∀ i, w i ∈ IntV I) (hβ : ∀ i, β i ∈ IntV I)
    (hW : Isot I.J (Submodule.span I.E (Set.range w))) (hβW : ∀ i, β i ∈ perp I.J (Submodule.span I.E (Set.range w))) :
    ∃ γ ∈ GamSet I M, ∀ v, uMat (γ v) =
      ex2 (-∑ i, xw (Formalism.REAL.Jm (I.ε v)) (atV I v (w i)) (((2 * M * c : ℕ) : ℂ) • atV I v (β i))) := by sorry
