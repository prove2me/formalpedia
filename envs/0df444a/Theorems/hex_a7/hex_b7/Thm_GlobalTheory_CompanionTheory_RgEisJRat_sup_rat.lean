-- Prove2me | Theorems.hex_a7.hex_b7.Thm_GlobalTheory_CompanionTheory_RgEisJRat_sup_rat
-- name    : GlobalTheory.CompanionTheory.RgEisJRat.sup_rat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:05:42.138936+00:00
-- url     : https://prove2.me/theorems/a7b7ce2f-1302-5556-a5fc-471ef8bebfef
-- title:
--   Rg Eis JRat: sup rat
-- statement:
--   The Rg Eis JRat construction uses the sup rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L177-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L177-L255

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

theorem GlobalTheory.CompanionTheory.RgEisJRat.sup_rat [TopologicalSpace R] {ε : ℤˣ} (A : Ad E R) (ν : 𝔸[F] →+* R) (r : R → 𝔸[F]) (δ : Eˣ)
    (α : IdeleGroup F) (ω : HeckeCharacter F) (hinj : Function.Injective A.i)
    (hB : Base A ε ν r δ α ω) (i : ι) (hi : ∀ x, x = i)
    (j : cover A ν ι →* A.U ε ι) (hj : IsJ δ j) (g : A.U ε ι) (hg : g ∈ A.uΓ ε ι) :
    ∃ x ∈ cΓ A ν ι, j x = g := by sorry
