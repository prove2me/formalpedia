-- Prove2me | Theorems.hex_a1.hex_8d.Thm_GroundTheory_Automorphic_GL2Classical_uniformizer_ne_zero
-- name    : GroundTheory.Automorphic.GL2Classical.uniformizer_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:53:38.238977+00:00
-- url     : https://prove2.me/theorems/a18d5f1e-772c-5635-8736-8474d0d85a52
-- title:
--   GL2 Classical: uniformizer ne zero
-- statement:
--   The GL2 Classical construction uses the uniformizer ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeSatake.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeSatake.lean#L54-L55

import Mathlib
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
import Definitions.hex_8f.hex_6e.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckePetersson
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_69.hex_d6.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatake
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm ValuativeRel Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Rat.HeightOneSpectrum
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
variable (p)

theorem GroundTheory.Automorphic.GL2Classical.uniformizer_ne_zero : (GLnLocal.uniformizer (Qp p) : Qp p) ≠ 0 := by sorry
