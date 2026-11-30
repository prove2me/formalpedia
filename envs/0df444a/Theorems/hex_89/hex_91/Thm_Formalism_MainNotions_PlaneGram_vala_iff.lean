-- Prove2me | Theorems.hex_89.hex_91.Thm_Formalism_MainNotions_PlaneGram_vala_iff
-- name    : Formalism.MainNotions.PlaneGram.vala_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T19:16:27.9367+00:00
-- url     : https://prove2.me/theorems/8991ced5-7afe-4c03-9ecb-72611e6699ef
-- title:
--   Plane Gram: vala iff
-- statement:
--   The Plane Gram construction uses the vala iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/AddMemSupportOfMemSupportCoefOut.lean#L917-L918
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/AddMemSupportOfMemSupportCoefOut.lean#L917-L918

import Definitions.hex_15.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MemPolKIff
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K] {L : Type} [DecidableEq L] {r : ℕ} (sg : L → Bool) (S : Finset L)

theorem Formalism.MainNotions.PlaneGram.vala_iff (θ : ℝ) (F : MvPolynomial (L × Fin r) K) :
    vala sg S θ F ↔ ((⌈θ⌉ : ℤ) : WithTop ℤ) ≤ valS sg S F := by sorry
