-- Prove2me | Theorems.hex_d6.hex_df.Thm_GlobalTheory_CompanionTheory_CellTop_isUnit_mix_iff
-- name    : GlobalTheory.CompanionTheory.CellTop.isUnit_mix_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:00:20.788541+00:00
-- url     : https://prove2.me/theorems/d6df6c29-28e2-56f6-aa66-3c3e0525f593
-- title:
--   Cell Top: is Unit mix iff
-- statement:
--   The Cell Top construction uses the is Unit mix iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L201-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L201-L220

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open scoped Matrix
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.CellTop.isUnit_mix_iff {e : R} (hee : e * e = e) (C : Matrix n n R) :
    IsUnit ((1 - e) • (1 : Matrix n n R) + e • C).det ↔ ∃ y : Matrix n n R, y * C = e • 1 := by sorry
