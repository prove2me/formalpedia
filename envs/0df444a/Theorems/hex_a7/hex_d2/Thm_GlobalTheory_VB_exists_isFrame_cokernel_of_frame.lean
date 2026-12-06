-- Prove2me | Theorems.hex_a7.hex_d2.Thm_GlobalTheory_VB_exists_isFrame_cokernel_of_frame
-- name    : GlobalTheory.VB.exists_isFrame_cokernel_of_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:09:20.144481+00:00
-- url     : https://prove2.me/theorems/a7d245a8-983f-5966-a927-db65826db705
-- title:
--   VB: exists is Frame cokernel of frame
-- statement:
--   The VB construction uses the exists is Frame cokernel of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientBundleFrameExists.lean#L56-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientBundleFrameExists.lean#L56-L106

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExists
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM sec_ext_of_cover)
open GlobalTheory.LB (exists_fun_of_cover)
open GlobalTheory.VB.CokerFrame

theorem GlobalTheory.VB.exists_isFrame_cokernel_of_frame :
    ∀ {X : Scheme.{0}} {F : X.Modules} {U : X.Opens} {N : ℕ} (P : VB.Sub F) (c : Fin N → Γ(F, U)),
      VB.IsFrame c → ∀ (l : ℕ), l ≤ N →
      (∀ (V : X.Opens) (h : V ≤ U) (a : Fin N → Γ(X, V)),
        (∑ j, a j • resM F h (c j)) ∈ P.sec V ↔ ∀ j : Fin N, l ≤ (j : ℕ) → a j = 0) →
      ∃ e : Fin (N - l) → Γ(cokernel P.incl, U), VB.IsFrame e := by sorry
