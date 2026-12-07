-- Prove2me | Theorems.hex_72.hex_d1.Thm_PositivityTheory_LocInh_graded_invariants
-- name    : PositivityTheory.LocInh.graded_invariants
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:30:03.500374+00:00
-- url     : https://prove2.me/theorems/72d19f0d-bb8d-5737-8887-7804aff26ad0
-- title:
--   Loc Inh: graded invariants
-- statement:
--   The Loc Inh construction uses the graded invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L119-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L119-L144

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6

theorem PositivityTheory.LocInh.graded_invariants {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
    (TT : LocTied6 l P AI) (Θ : MainNotions.LocalSituation.ThetaL P AI) (K : FinExt l) (n : ℤ)
    (e : P.R.BdR) (he : e ∈ (P.PD K).Fil n)
    (hg : ∀ g, (P.PD K).actdR g e - e ∈ (P.PD K).Fil (n + 1)) :
    ∃ κ ∈ (P.PD K).Fil 0, (∀ g, (P.PD K).actdR g κ = κ) ∧ (n ≠ 0 → κ = 0) ∧
      e - κ ∈ (P.PD K).Fil (n + 1) := by sorry
