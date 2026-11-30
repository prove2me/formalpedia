-- Prove2me | Theorems.hex_83.hex_8f.Thm_Formalism_MainNotions_G_Joints_fock_nondeg
-- name    : Formalism.MainNotions.G.Joints.fock_nondeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:46:04.036233+00:00
-- url     : https://prove2.me/theorems/838f9cd2-7754-562c-b6d7-4ca4c9c32480
-- title:
--   Joints: fock nondeg
-- statement:
--   The Joints construction uses the fock nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1509-L1523
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1509-L1523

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

theorem Formalism.MainNotions.G.Joints.fock_nondeg {K : Type*} [Field K] [CharZero K] {ι : Type*} {r : ℕ} (d : ι → ℕ)
    (u u' : MvPolynomial (ι × Fin r) K) (hu : u ∈ Pol K r d) (hu' : u' ∈ Pol K r d)
    (h : ∀ G ∈ Pol K r d, fock u G = fock u' G) : u = u' := by sorry
