-- Prove2me | Theorems.hex_c6.hex_31.Thm_P2M_GroundTheory_Heights__Theta_hasSignatureAt_one_8b2e06572726
-- name    : P2M_GroundTheory_Heights__Theta_hasSignatureAt_one_8b2e06572726
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:24:18.123483+00:00
-- url     : https://prove2.me/theorems/c631bff8-edf9-5f4a-9027-c2cfc5316880
-- title:
--   P2 M Ground Theory Heights  Theta has Signature At one 8b2e06572726: P2 M Ground Theory Heights  Theta has Signature At one 8b2e06572726
-- statement:
--   The P2 M Ground Theory Heights  Theta has Signature At one 8b2e06572726 construction uses the P2 M Ground Theory Heights  Theta has Signature At one 8b2e06572726 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L133-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L133-L142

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

theorem P2M_GroundTheory_Heights__Theta_hasSignatureAt_one_8b2e06572726 (w : InfinitePlace F) (M : ℕ) :
    HasSignatureAt (unitForm F E M) w M 0 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«hasSignatureAt_one» := P2M_GroundTheory_Heights__Theta_hasSignatureAt_one_8b2e06572726
