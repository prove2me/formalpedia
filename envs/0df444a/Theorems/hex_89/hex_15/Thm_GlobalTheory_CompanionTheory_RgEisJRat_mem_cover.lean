-- Prove2me | Theorems.hex_89.hex_15.Thm_GlobalTheory_CompanionTheory_RgEisJRat_mem_cover
-- name    : GlobalTheory.CompanionTheory.RgEisJRat.mem_cover
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:50:33.294633+00:00
-- url     : https://prove2.me/theorems/891574b8-38b5-5420-ad6b-ef0afacf2340
-- title:
--   Rg Eis JRat: mem cover
-- statement:
--   The Rg Eis JRat construction uses the mem cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L133-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L133-L138

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisJRat.mem_cover (A : Ad E R) (ν : 𝔸[F] →+* R) (x : Rˣ × GL (ι ⊕ ι) 𝔸[F]) :
    x ∈ cover A ν ι ↔ (x.1 : R) * A.σ (x.1 : R) *
      ν ((Matrix.GeneralLinearGroup.det x.2 : 𝔸[F]ˣ) : 𝔸[F]) = 1 := by sorry
