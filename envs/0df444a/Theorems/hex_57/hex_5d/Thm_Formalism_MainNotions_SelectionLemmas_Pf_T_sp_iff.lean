-- Prove2me | Theorems.hex_57.hex_5d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_sp_iff
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.sp_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:59:16.193536+00:00
-- url     : https://prove2.me/theorems/575d6c2e-6ed2-5ad8-85f3-1db01be9dcb5
-- title:
--   T: sp iff
-- statement:
--   The T construction uses the sp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DplusLeBeA.lean#L76-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DplusLeBeA.lean#L76-L98

import Definitions.hex_f3.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_WindowSmall
import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}
variable {n0 : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} {od : Fin N → Fin N} {bb : Fin N → ℝ} {a La : ℝ} {p : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.sp_iff (H : HypT N n0 r K LL B od bb a La p) (μ : Fin (N + 1) → Fin (r + K) → ℤ) :
    μ ∈ SP (r := r) (K := K) LL n0 B ↔ VP LL n0 B N μ := by sorry
