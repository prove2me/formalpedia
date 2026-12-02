-- Prove2me | Theorems.hex_71.hex_5e.Thm_P2M_GroundTheory_Heights__Theta_isSelfDualAt_latticeAt_std_6580c02785bd
-- name    : P2M_GroundTheory_Heights__Theta_isSelfDualAt_latticeAt_std_6580c02785bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T15:24:03.189639+00:00
-- url     : https://prove2.me/theorems/715ed549-15d6-5894-be01-ce899a1ba8af
-- title:
--   P2 M Ground Theory Heights  Theta is Self Dual At lattice At std 6580c02785bd: P2 M Ground Theory Heights  Theta is Self Dual At lattice At std 6580c02785bd
-- statement:
--   The P2 M Ground Theory Heights  Theta is Self Dual At lattice At std 6580c02785bd construction uses the P2 M Ground Theory Heights  Theta is Self Dual At lattice At std 6580c02785bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L272-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/IsSelfDualAtLatticeAtStd.lean#L272-L275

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
variable (v : HeightOneSpectrum (𝓞 F))

theorem P2M_GroundTheory_Heights__Theta_isSelfDualAt_latticeAt_std_6580c02785bd (M : ℕ) :
    IsSelfDualAt v (unitForm F E M) (latticeAt v (stdLattice M)) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«isSelfDualAt_latticeAt_std» := P2M_GroundTheory_Heights__Theta_isSelfDualAt_latticeAt_std_6580c02785bd
