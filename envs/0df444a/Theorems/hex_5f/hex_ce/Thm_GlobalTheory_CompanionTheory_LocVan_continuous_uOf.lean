-- Prove2me | Theorems.hex_5f.hex_ce.Thm_GlobalTheory_CompanionTheory_LocVan_continuous_uOf
-- name    : GlobalTheory.CompanionTheory.LocVan.continuous_uOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:21:39.008301+00:00
-- url     : https://prove2.me/theorems/5fceb337-d6d7-5fb7-895e-a183a55f21cb
-- title:
--   Loc Van: continuous u Of
-- statement:
--   The Loc Van construction uses the continuous u Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousConjNilSymm.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousConjNilSymm.lean#L38-L45

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.continuous_uOf {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} :
    Continuous (uOf : nilrad W₁ W₂ → GL (Fin n) ℂ) := by sorry
