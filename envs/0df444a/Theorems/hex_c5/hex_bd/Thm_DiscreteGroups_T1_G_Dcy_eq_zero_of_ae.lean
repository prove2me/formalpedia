-- Prove2me | Theorems.hex_c5.hex_bd.Thm_DiscreteGroups_T1_G_Dcy_eq_zero_of_ae
-- name    : DiscreteGroups.T1.G.Dcy.eq_zero_of_ae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:17:47.124624+00:00
-- url     : https://prove2.me/theorems/c5bdaf45-83ba-564a-86c0-323e61c5292f
-- title:
--   Dcy: eq zero of ae
-- statement:
--   The Dcy construction uses the eq zero of ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenC.lean#L17-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenC.lean#L17-L47

import Definitions.hex_05.hex_f2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenB
import Definitions.hex_cb.hex_b3.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenC
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_93.hex_63.Thm_GlobalTheory_SchurConst_eq_zero_of_ae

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
open scoped ENNReal Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.Dcy
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.Dcy.eq_zero_of_ae (D : Dom E n 0) {π : CuspSub E n} {φ : Sm E n} (hφ : φ ∈ π.V)
    (h : ∀ᵐ x ∂D.ν, φ.1 x.1 = 0) : φ = 0 := by sorry
