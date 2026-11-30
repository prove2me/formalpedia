-- Prove2me | Theorems.hex_5f.hex_a3.Thm_GlobalTheory_TamOne_IdealLoc_latLoc_smul_iff_of_frame
-- name    : GlobalTheory.TamOne.IdealLoc.latLoc_smul_iff_of_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:00:43.385426+00:00
-- url     : https://prove2.me/theorems/5fa3975c-e9ea-5942-8e99-8736e2084168
-- title:
--   Ideal Loc: lat Loc smul iff of frame
-- statement:
--   The Ideal Loc construction uses the lat Loc smul iff of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIdealSmulMemIff.lean#L35-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIdealSmulMemIff.lean#L35-L105

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIdealSmulMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IdealLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.TamOne.IdealLoc.latLoc_smul_iff_of_frame (L : Submodule (𝓞 E) (Fin n → E)) (𝔞 : Ideal (𝓞 E)) (v : HeightOneSpectrum (𝓞 F))
    (h : GL (Fin n) (Fv F v ⊗[F] E))
    (hh : ∀ z : Fin n → Fv F v ⊗[F] E, z ∈ latLoc F L v ↔
      ∀ i, (((h⁻¹ : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ z) i ∈ intLoc F E v)
    (z : Fin n → Fv F v ⊗[F] E) :
    z ∈ latLoc F (𝔞 • L) v ↔ ∀ i, ∃ t ∈ 𝔞.map (intLocIncl (E := E) v),
      ((t : intLoc F E v) : Fv F v ⊗[F] E) =
        (((h⁻¹ : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) *ᵥ z) i := by sorry
