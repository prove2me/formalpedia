-- Prove2me | Theorems.hex_60.hex_42.Thm_Formalism_MainNotions_G_Joints_polProj_of_mem
-- name    : Formalism.MainNotions.G.Joints.polProj_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:10:10.32767+00:00
-- url     : https://prove2.me/theorems/60422160-ec88-47c9-bb13-e2ba1da29f6a
-- title:
--   Joints: pol Proj of mem
-- statement:
--   The Joints construction uses the pol Proj of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1384-L1393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1384-L1393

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
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}

theorem Formalism.MainNotions.G.Joints.polProj_of_mem (d : ι → ℕ) (F : MvPolynomial (ι × Fin r) K) (hF : F ∈ Pol K r d) : polProj K d F = F := by sorry
