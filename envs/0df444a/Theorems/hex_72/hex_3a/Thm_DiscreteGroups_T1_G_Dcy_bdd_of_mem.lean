-- Prove2me | Theorems.hex_72.hex_3a.Thm_DiscreteGroups_T1_G_Dcy_bdd_of_mem
-- name    : DiscreteGroups.T1.G.Dcy.bdd_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:07:17.838344+00:00
-- url     : https://prove2.me/theorems/723a339f-d97d-58ae-8e7c-bdb6f61cec5e
-- title:
--   Dcy: bdd of mem
-- statement:
--   The Dcy construction uses the bdd of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenA.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenA.lean#L49-L55

import Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_73.hex_1b.Thm_GroundTheory_Automorphic_Spherical_bdd_of_mem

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

theorem DiscreteGroups.T1.G.Dcy.bdd_of_mem {π : CuspSub E n} (hθ : ThetaFix π) {ψ : Sm E n} (hψ : ψ ∈ π.V) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : H E n 0, |ldet x| ≤ R → ‖ψ.1 x.1‖ ≤ C := by sorry
