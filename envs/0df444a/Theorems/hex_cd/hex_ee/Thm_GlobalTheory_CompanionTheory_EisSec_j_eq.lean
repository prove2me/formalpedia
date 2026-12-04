-- Prove2me | Theorems.hex_cd.hex_ee.Thm_GlobalTheory_CompanionTheory_EisSec_j_eq
-- name    : GlobalTheory.CompanionTheory.EisSec.j_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:24:41.090645+00:00
-- url     : https://prove2.me/theorems/cdee28b6-a147-51ee-845a-f70940fa13ad
-- title:
--   Eis Sec: j eq
-- statement:
--   The Eis Sec construction uses the j eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L223-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L223-L242

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : Ad E R} {ε : ℤˣ}
variable [TopologicalSpace R] {ν : 𝔸[F] →+* R} {r : R → 𝔸[F]} {δ : Eˣ} {α : IdeleGroup F} {ω : HeckeCharacter F}

theorem GlobalTheory.CompanionTheory.EisSec.j_eq {j : cover A ν ι →* A.U ε ι} (hj : IsJ δ j) {i : ι} (hi : ∀ x, x = i) (c : cover A ν ι) (g : A.U ε ι)
    (x y : 𝔸[F]) (hc : ((c.1.1 : Rˣ) : R) = (g.1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inr i) (.inr i))
    (hh : ((c.1.2 : GL (ι ⊕ ι) 𝔸[F]) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri x y)
    (h11 : (g.1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inr i) (.inr i) * ν x = (g.1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inl i) (.inl i))
    (h12 : (g.1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inr i) (.inr i) * (ν y * A.i δ) =
      (g.1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inl i) (.inr i))
    (h21 : (g.1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (.inr i) (.inl i) = 0) : j c = g := by sorry
