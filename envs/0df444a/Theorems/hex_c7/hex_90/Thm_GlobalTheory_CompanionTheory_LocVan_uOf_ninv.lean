-- Prove2me | Theorems.hex_c7.hex_90.Thm_GlobalTheory_CompanionTheory_LocVan_uOf_ninv
-- name    : GlobalTheory.CompanionTheory.LocVan.uOf_ninv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:40:56.531605+00:00
-- url     : https://prove2.me/theorems/c790d4d2-b5c1-5435-b127-c88823d66b11
-- title:
--   Loc Van: u Of ninv
-- statement:
--   The Loc Van construction uses the u Of ninv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableNilrad.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableNilrad.lean#L64-L69

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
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
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.uOf_ninv {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (hW : W₁ ≤ W₂) (X : nilrad W₁ W₂) :
    uOf (ninv hW X) = (uOf X)⁻¹ := by sorry
