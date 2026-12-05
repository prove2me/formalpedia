-- Prove2me | Theorems.hex_95.hex_2a.Thm_GlobalTheory_CompanionTheory_RgEisJRat_second
-- name    : GlobalTheory.CompanionTheory.RgEisJRat.second
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:04:41.552814+00:00
-- url     : https://prove2.me/theorems/952a2e7b-9abf-56fd-8f07-713ca3fd980b
-- title:
--   Rg Eis JRat: second
-- statement:
--   The Rg Eis JRat construction uses the second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L257-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L257-L285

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

theorem GlobalTheory.CompanionTheory.RgEisJRat.second (A : Ad E R) (ν : 𝔸[F] →+* R) (i : ι) (hi : ∀ x, x = i) (g : GL (ι ⊕ ι) 𝔸[F])
    (hg : g ∈ (adStd F).ratGL (ι ⊕ ι)) :
    ∃ γ ∈ cΓ A ν ι, g * (prj A ν ι γ)⁻¹ ∈ stab 𝔸[F] ({Sum.inl i} : Set (ι ⊕ ι)) := by sorry
