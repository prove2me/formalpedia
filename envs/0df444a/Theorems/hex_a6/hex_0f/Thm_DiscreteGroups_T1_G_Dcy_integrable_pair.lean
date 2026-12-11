-- Prove2me | Theorems.hex_a6.hex_0f.Thm_DiscreteGroups_T1_G_Dcy_integrable_pair
-- name    : DiscreteGroups.T1.G.Dcy.integrable_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:06:34.96187+00:00
-- url     : https://prove2.me/theorems/a60f5b40-9fcc-5c02-9044-d3a131146296
-- title:
--   Dcy: integrable pair
-- statement:
--   The Dcy construction uses the integrable pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenA.lean#L73-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenA.lean#L73-L91

import Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.Dcy
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.Dcy.integrable_pair (hn : 1 ≤ n) (D : Dom E n 0) {π : CuspSub E n} (hθ : ThetaFix π) {ψ φ : Sm E n}
    (hψ : ψ ∈ π.V) (hφ : φ ∈ π.V) (U V : ℝ → ℂ) (hU : Continuous U) (hV : Continuous V) (R : ℝ)
    (hUs : ∀ s, R < |s| → U s = 0) :
    Integrable (fun x : H E n 0 => starRingEnd ℂ (ψ.1 x.1 * U (ldet x)) * (φ.1 x.1 * V (ldet x))) D.ν := by sorry
