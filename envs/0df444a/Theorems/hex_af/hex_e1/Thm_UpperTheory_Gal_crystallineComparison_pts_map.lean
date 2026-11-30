-- Prove2me | Theorems.hex_af.hex_e1.Thm_UpperTheory_Gal_crystallineComparison_pts_map
-- name    : UpperTheory.Gal.crystallineComparison.pts_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:08:10.142705+00:00
-- url     : https://prove2.me/theorems/afe154a6-1de0-4c6e-b044-2c17319d55b4
-- title:
--   crystalline Comparison: pts map
-- statement:
--   The crystalline Comparison construction uses the pts map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/SameNormBasic.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/SameNormBasic.lean#L10-L18

import Mathlib
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_SameNormBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.pts_map {J P Q : Type} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)] (a : J → ℕ) (v : ∀ j, I j → P) (g : P → Q) :
    (pts a v).map g = pts a fun j i => g (v j i) := by sorry
