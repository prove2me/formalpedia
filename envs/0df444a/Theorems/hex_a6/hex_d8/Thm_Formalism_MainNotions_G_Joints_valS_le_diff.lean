-- Prove2me | Theorems.hex_a6.hex_d8.Thm_Formalism_MainNotions_G_Joints_valS_le_diff
-- name    : Formalism.MainNotions.G.Joints.valS_le_diff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:46:41.481128+00:00
-- url     : https://prove2.me/theorems/a6d8365a-b448-59f2-9277-81138b9281de
-- title:
--   Joints: val S le diff
-- statement:
--   The Joints construction uses the val S le diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1081-L1154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1081-L1154

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.valS_le_diff {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n] (LL : Letters ι)
    (S : Set ι) (V : Finset ι) (d : ι → ℕ) (hVS : (↑V : Set ι) ⊆ S) (hV : ∀ i ∈ V, LL.vec i = true)
    (F : MvPolynomial (ι × Fin n) R) (hF : F ∈ Pol R n d) :
    valS LL S F ≤ valS LL (S \ (↑V : Set ι)) F + (((∑ i ∈ V, d i : ℕ) : ℤ) : WithTop ℤ) := by sorry
