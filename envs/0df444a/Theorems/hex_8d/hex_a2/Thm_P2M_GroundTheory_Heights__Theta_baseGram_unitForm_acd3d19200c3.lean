-- Prove2me | Theorems.hex_8d.hex_a2.Thm_P2M_GroundTheory_Heights__Theta_baseGram_unitForm_acd3d19200c3
-- name    : P2M_GroundTheory_Heights__Theta_baseGram_unitForm_acd3d19200c3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:24:20.048947+00:00
-- url     : https://prove2.me/theorems/8da24f08-c280-5e96-ab91-1f9230082097
-- title:
--   P2 M Ground Theory Heights  Theta base Gram unit Form acd3d19200c3: P2 M Ground Theory Heights  Theta base Gram unit Form acd3d19200c3
-- statement:
--   The P2 M Ground Theory Heights  Theta base Gram unit Form acd3d19200c3 construction uses the P2 M Ground Theory Heights  Theta base Gram unit Form acd3d19200c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L121-L126

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Module Matrix NumberField IsDedekindDomain TensorProduct GroundTheory.Automorphic
set_option linter.unusedSectionVars false
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

theorem P2M_GroundTheory_Heights__Theta_baseGram_unitForm_acd3d19200c3 (R : Type*) [Field R] [Algebra F R] (M : ℕ) :
    baseGram R (unitForm F E M) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«baseGram_unitForm» := P2M_GroundTheory_Heights__Theta_baseGram_unitForm_acd3d19200c3
