-- Prove2me | Theorems.hex_d2.hex_6f.Thm_GlobalTheory_VB_exists_isFrame_sub_of_vanishing
-- name    : GlobalTheory.VB.exists_isFrame_sub_of_vanishing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:11:53.68961+00:00
-- url     : https://prove2.me/theorems/d26f1d3d-070e-5653-9f58-a51a3c75a25b
-- title:
--   VB: exists is Frame sub of vanishing
-- statement:
--   The VB construction uses the exists is Frame sub of vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubbundleFrameExists.lean#L20-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubbundleFrameExists.lean#L20-L69

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameExists
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.VB
open GlobalTheory.QCoh (appLinear appLinear_apply)
open GlobalTheory.Twist (app_resM)

theorem GlobalTheory.VB.exists_isFrame_sub_of_vanishing {X : Scheme.{0}} {F : X.Modules} {U : X.Opens} {N : ℕ}
    (P : VB.Sub F) (c : Fin N → Γ(F, U)) (hc : VB.IsFrame c) (l : ℕ) (hl : l ≤ N)
    (hP : ∀ (V : X.Opens) (h : V ≤ U) (a : Fin N → Γ(X, V)),
      (∑ j, a j • resM F h (c j)) ∈ P.sec V ↔ ∀ j : Fin N, l ≤ (j : ℕ) → a j = 0) :
    ∃ e : Fin l → Γ(P.toMod, U), VB.IsFrame e := by sorry
