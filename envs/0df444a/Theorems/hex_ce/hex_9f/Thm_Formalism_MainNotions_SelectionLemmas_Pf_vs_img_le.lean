-- Prove2me | Theorems.hex_ce.hex_9f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_vs_img_le
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.vs_img_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:45:43.497965+00:00
-- url     : https://prove2.me/theorems/ce9ff0f3-f47c-5a6a-a1a6-5ec83696fd33
-- title:
--   Pf: vs img le
-- statement:
--   The Pf construction uses the vs img le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L343-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L343-L369

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K]

theorem Formalism.MainNotions.SelectionLemmas.Pf.vs_img_le (he : Even n') {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (p : ℕ) (j : ℤ)
    (m : ℤ × Fin (r + K) →₀ ℕ) (hm : ∀ v ∈ m.support, v ∈ okVars F K j) :
    vsDeg (imgMon (fun v : ℤ × Fin (r + K) => (posOf n' v.1, v.2)) (fun v => p ^ F.dist j v.1) m) ≤
      ∑ x ∈ nonW F j, p ^ F.dist j x * ordDeg m x := by sorry
