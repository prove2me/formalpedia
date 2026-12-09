-- Prove2me | Theorems.hex_ba.hex_22.Thm_DiscreteGroups_T1_G_CP_cp_core
-- name    : DiscreteGroups.T1.G.CP.cp_core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:50:03.915355+00:00
-- url     : https://prove2.me/theorems/ba221d54-9cba-53d3-a06f-c15b20d46fc5
-- title:
--   CP: cp core
-- statement:
--   The CP construction uses the cp core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/CuspPair.lean#L17-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/CuspPair.lean#L17-L194

import Definitions.hex_a8.hex_23.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairA
import Definitions.hex_a3.hex_ce.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPair
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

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
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
  GroundTheory.Automorphic.Reduction
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Rs.JInitBnd
open scoped Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.CP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.CP.cp_core (hRD : GlobalTheory.Published.CuspRapidDecaySiegelGL) (ψ φ : Sm E n) (hψ : IsCuspForm ψ)
    (hZ : ∀ t g, ψ.1 (splitCentre E n t * g) = ψ.1 g) (hφ : IsAutForm φ)
    {Ω : Set (GA E n)} (hΩ : IsCompact Ω) (R : ℝ) :
    ∃ C : ℝ, ∀ x : GA E n, |logAbs x.val.det| ≤ R → ∀ z ∈ Ω, ‖ψ.1 x‖ * ‖φ.1 (x * z)‖ ≤ C := by sorry
