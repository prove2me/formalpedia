-- Prove2me | Theorems.hex_7e.hex_37.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_transvectionGL
-- name    : GroundTheory.Automorphic.AdelicGLn.continuous_transvectionGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:43:20.605142+00:00
-- url     : https://prove2.me/theorems/7e375fdf-55d8-4aba-9672-34baf21a9d42
-- title:
--   Adelic GLn: continuous transvection GL
-- statement:
--   The Adelic GLn construction uses the continuous transvection GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L72-L83

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)

theorem GroundTheory.Automorphic.AdelicGLn.continuous_transvectionGL {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (i j : Fin n) (h : i ≠ j) :
    Continuous fun c : R => transvectionGL (Fin n) R ⟨i, j, h, c⟩ := by sorry
