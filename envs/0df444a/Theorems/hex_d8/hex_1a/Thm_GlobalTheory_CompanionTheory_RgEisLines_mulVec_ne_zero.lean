-- Prove2me | Theorems.hex_d8.hex_1a.Thm_GlobalTheory_CompanionTheory_RgEisLines_mulVec_ne_zero
-- name    : GlobalTheory.CompanionTheory.RgEisLines.mulVec_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:46:10.710529+00:00
-- url     : https://prove2.me/theorems/d81a2430-cff6-41ba-a78d-ea108da9d9f1
-- title:
--   Rg Eis Lines: mul Vec ne zero
-- statement:
--   The Rg Eis Lines construction uses the mul Vec ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean#L24-L29

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_5f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisLines
variable {k R : Type} [Field k] [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisLines.mulVec_ne_zero (A : GL ι k) {u : ι → k} (hu : u ≠ 0) : (A : Matrix ι ι k) *ᵥ u ≠ 0 := by sorry
