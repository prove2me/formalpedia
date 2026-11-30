-- Prove2me | Theorems.hex_a5.hex_0e.Thm_DiscreteGroups_sglob_LConvGenM_peel_N
-- name    : DiscreteGroups.sglob.LConvGenM.peel_N
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:21.525908+00:00
-- url     : https://prove2.me/theorems/a50e1814-e35b-5027-b11c-e438ca9bf541
-- title:
--   LConv Gen M: peel N
-- statement:
--   The LConv Gen M construction uses the peel N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/GoodColUInv.lean#L33-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/GoodColUInv.lean#L33-L82

import Definitions.hex_c3.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_MulRowOfGood
import Definitions.hex_48.hex_47.Def_Development_DiscreteGroups_GlobalIrreducibility_GoodColUInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}

theorem DiscreteGroups.sglob.LConvGenM.peel_N (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j) {g : GL (Fin n) k} (hg : g ∈ Nset j) :
    colU j (-(fun i => (g : Matrix (Fin n) (Fin n) k) i ⟨j, hj⟩)) * g ∈ Nset (j + 1) ∧
    sdS j (g : Matrix (Fin n) (Fin n) k) =
      sdS (j + 1) ((colU j (-(fun i => (g : Matrix (Fin n) (Fin n) k) i ⟨j, hj⟩)) * g : GL (Fin n) k) :
        Matrix (Fin n) (Fin n) k) + (g : Matrix (Fin n) (Fin n) k) ⟨j - 1, by omega⟩ ⟨j, hj⟩ := by sorry
