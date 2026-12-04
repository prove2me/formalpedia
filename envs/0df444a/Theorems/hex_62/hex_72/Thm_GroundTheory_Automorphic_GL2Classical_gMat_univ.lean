-- Prove2me | Theorems.hex_62.hex_72.Thm_GroundTheory_Automorphic_GL2Classical_gMat_univ
-- name    : GroundTheory.Automorphic.GL2Classical.gMat_univ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:43.004967+00:00
-- url     : https://prove2.me/theorems/627284d7-3136-5233-b8f0-cce5c6e06af3
-- title:
--   GL2 Classical: g Mat univ
-- statement:
--   The GL2 Classical construction uses the g Mat univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeSatake.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeSatake.lean#L66-L70

import Mathlib
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
import Definitions.hex_8f.hex_6e.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckePetersson
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_69.hex_d6.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatake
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
variable {N : ℕ} [NeZero N]
open Spherical Iwasawa
variable {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.gMat_univ (c : Pairs (Finset.univ : Finset (Fin 2)) → 𝓀[Qp p]) :
    gMat Finset.univ c = torusPow (Qp p) 2 (fun _ => 1) := by sorry
