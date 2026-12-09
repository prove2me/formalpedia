-- Prove2me | Theorems.hex_94.hex_ea.Thm_DiscreteGroups_T1_G_CP_cp_supp
-- name    : DiscreteGroups.T1.G.CP.cp_supp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:15:49.484624+00:00
-- url     : https://prove2.me/theorems/94ea65ae-8890-52df-9928-db032b3d5901
-- title:
--   CP: cp supp
-- statement:
--   The CP construction uses the cp supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/CuspPairB.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/CuspPairB.lean#L24-L27

import Definitions.hex_a3.hex_ce.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPair
import Definitions.hex_63.hex_49.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairB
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
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.CP
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.CP.cp_supp (D : Dom E n 0) (hvol : ∀ R : ℝ, D.ν {x | |ldet x| ≤ R} < ⊤) {u : ℝ → ℂ}
    (hus : HasCompactSupport u) : D.ν {x | u (ldet x) ≠ 0} < ⊤ := by sorry
