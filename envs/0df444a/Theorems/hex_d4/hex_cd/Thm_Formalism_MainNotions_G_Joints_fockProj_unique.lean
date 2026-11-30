-- Prove2me | Theorems.hex_d4.hex_cd.Thm_Formalism_MainNotions_G_Joints_fockProj_unique
-- name    : Formalism.MainNotions.G.Joints.fockProj_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:23.411136+00:00
-- url     : https://prove2.me/theorems/d4cd8eac-f875-5aee-af80-c75460a19f1f
-- title:
--   Joints: fock Proj unique
-- statement:
--   The Joints construction uses the fock Proj unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1525-L1535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1525-L1535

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

theorem Formalism.MainNotions.G.Joints.fockProj_unique {K : Type*} [Field K] [CharZero K] {ι : Type*} {r : ℕ} (d : ι → ℕ)
    (U : Set (MvPolynomial (ι × Fin r) K)) (π π' : MvPolynomial (ι × Fin r) K →ₗ[K] MvPolynomial (ι × Fin r) K)
    (h : Formalism.MainNotions.PlaneGramData.IsFockProj d U π) (h' : Formalism.MainNotions.PlaneGramData.IsFockProj d U π') :
    ∀ F ∈ Pol K r d, π F = π' F := by sorry
