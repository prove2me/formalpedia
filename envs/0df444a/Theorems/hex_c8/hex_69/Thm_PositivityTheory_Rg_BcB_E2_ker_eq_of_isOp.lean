-- Prove2me | Theorems.hex_c8.hex_69.Thm_PositivityTheory_Rg_BcB_E2_ker_eq_of_isOp
-- name    : PositivityTheory.Rg.BcB.E2.ker_eq_of_isOp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:42:41.756461+00:00
-- url     : https://prove2.me/theorems/c869a288-96f5-51fa-a2ca-bd3faf333623
-- title:
--   E2: ker eq of is Op
-- statement:
--   The E2 construction uses the ker eq of is Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/ConvEqOfIsROp.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/ConvEqOfIsROp.lean#L31-L46

import Definitions.hex_d9.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OrthogonalKeepingHolds
import Definitions.hex_ad.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_ConvEqOfIsROp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E2

theorem PositivityTheory.Rg.BcB.E2.ker_eq_of_isOp (X : Ctx) {ι : Type} [Fintype ι] {Φ Φ' : Matrix ι ι (X.G → ℂ)} {T : X.Hs ι →L[ℂ] X.Hs ι}
    (h : ∀ i j, Tst (Φ i j)) (h' : ∀ i j, Tst (Φ' i j)) (hT : X.IsOp Φ T) (hT' : X.IsOp Φ' T) (i j : ι) (x y : X.G) :
    ker X.Γ (Φ i j) x y = ker X.Γ (Φ' i j) x y := by sorry
