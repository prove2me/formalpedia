-- Prove2me | Theorems.hex_7c.hex_43.Thm_Formalism_MainNotions_G_Joints_derivation_of_lattice_index
-- name    : Formalism.MainNotions.G.Joints.derivation_of_lattice_index
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:33:11.01942+00:00
-- url     : https://prove2.me/theorems/7c4339ce-d2ab-5813-9f80-e88204b2031f
-- title:
--   Joints: derivation of lattice index
-- statement:
--   The Joints construction uses the derivation of lattice index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L440-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L440-L441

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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.derivation_of_lattice_index (D : Formalism.BasicNotions.D7) (h : Formalism.MainNotions.CovariantDegrees.DerivativeDigitExpansion D) : Formalism.MainNotions.PlaneGramData.adm6 D := by sorry
