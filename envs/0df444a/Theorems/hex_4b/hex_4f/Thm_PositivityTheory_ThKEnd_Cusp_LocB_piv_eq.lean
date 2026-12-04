-- Prove2me | Theorems.hex_4b.hex_4f.Thm_PositivityTheory_ThKEnd_Cusp_LocB_piv_eq
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.piv_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:48:19.564317+00:00
-- url     : https://prove2.me/theorems/4b4fe19c-e679-52ee-b4af-c64b8b6bb730
-- title:
--   Loc B: piv eq
-- statement:
--   The Loc B construction uses the piv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L123-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L123-L142

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}

theorem PositivityTheory.ThKEnd.Cusp.LocB.piv_eq (h : IsUnif ϖ) (a : Fin n) (i : Fin d) (e e' : Fin n → Fin d → ℤ)
    (he : ∀ x y, e' x y = e x y + if x = a ∧ y = i then 1 else 0) :
    (Piv ϖ a i e).indicator (1 : Matrix (Fin n) (Fin d) k → ℂ) = (Box ϖ e).indicator 1 - (Box ϖ e').indicator 1 := by sorry
