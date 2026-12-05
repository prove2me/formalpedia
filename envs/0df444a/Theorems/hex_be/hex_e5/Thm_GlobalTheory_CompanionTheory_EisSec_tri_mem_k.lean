-- Prove2me | Theorems.hex_be.hex_e5.Thm_GlobalTheory_CompanionTheory_EisSec_tri_mem_k
-- name    : GlobalTheory.CompanionTheory.EisSec.tri_mem_k
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:24:42.322585+00:00
-- url     : https://prove2.me/theorems/bee5ba02-f3f9-55b3-bd7b-c2fc186264fe
-- title:
--   Eis Sec: tri mem k
-- statement:
--   The Eis Sec construction uses the tri mem k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L277-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L277-L287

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

theorem GlobalTheory.CompanionTheory.EisSec.tri_mem_k {i : ι} (hi : ∀ x, x = i) (κ : GL (ι ⊕ ι) 𝔸[F]) (a b a' b' : 𝔸[F])
    (hv : (κ : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri a b)
    (hv' : ((κ⁻¹ : GL (ι ⊕ ι) 𝔸[F]) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri a' b')
    (ha : a ∈ intAd F) (hb : b ∈ intAd F) (ha' : a' ∈ intAd F) (hb' : b' ∈ intAd F)
    (hu : ∀ v, star ((adStd F).φ v a) * (adStd F).φ v a = 1 ∧ (adStd F).φ v b = 0) :
    κ ∈ (adStd F).kGL (ι ⊕ ι) := by sorry
