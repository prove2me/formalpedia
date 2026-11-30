-- Prove2me | Theorems.hex_69.hex_a0.Thm_Formalism_MainNotions_Gaps_MI_mat_eq_one
-- name    : Formalism.MainNotions.Gaps.MI.mat_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:38:56.861804+00:00
-- url     : https://prove2.me/theorems/69a00ca7-2b7d-56f6-85cd-539005a9fc67
-- title:
--   MI: mat eq one
-- statement:
--   The MI construction uses the mat eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralRed.lean#L20-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/MassIntegralRed.lean#L20-L65

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_58.hex_5d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI

theorem Formalism.MainNotions.Gaps.MI.mat_eq_one {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n R) (t : ℕ) (ht : IsUnit (t : R)) (hC : C ^ t = 1)
    (hmod : ∀ i j, (C - 1) i j ∈ Ideal.jacobson (⊥ : Ideal R)) : C = 1 := by sorry
