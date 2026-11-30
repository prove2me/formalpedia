-- Prove2me | Theorems.hex_7f.hex_e1.Thm_GroundTheory_Automorphic_FourierWhittaker_infEmb_expG_dirMat
-- name    : GroundTheory.Automorphic.FourierWhittaker.infEmb_expG_dirMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:43:11.306985+00:00
-- url     : https://prove2.me/theorems/7fe1f40a-d2c2-48a3-86e3-fc3cb2d431dc
-- title:
--   Fourier Whittaker: inf Emb exp G dir Mat
-- statement:
--   The Fourier Whittaker construction uses the inf Emb exp G dir Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L246-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L246-L307

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.infEmb_expG_dirMat (k : ℕ) (hk : k < n) (p : Fin k × BIdx K) (s : ℝ) :
    infEmb K n ((isExpLieAlgebra K n).expG (s • ⟨dirMat k p, Submodule.mem_top⟩)) =
      colGL k (torusPt (Pi.single p s)) := by sorry
