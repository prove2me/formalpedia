-- Prove2me | Theorems.hex_7c.hex_ad.Thm_GlobalTheory_BlockComplement_exists_complement
-- name    : GlobalTheory.BlockComplement.exists_complement
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:56:59.799141+00:00
-- url     : https://prove2.me/theorems/7cad5c39-6ebb-411e-93f0-e37a22243c97
-- title:
--   Block Complement: exists complement
-- statement:
--   The Block Complement construction uses the exists complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemisimpleOfInjective.lean#L162-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemisimpleOfInjective.lean#L162-L207

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockComplement
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
variable {O Γ : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [TopologicalSpace O]
  [IsTopologicalRing O] [Group Γ] [TopologicalSpace Γ]

theorem GlobalTheory.BlockComplement.exists_complement {L : Type} [Field L] [CharZero L] (φ : FractionRing O →+* L) {n a t : ℕ}
    (hn : n = a + t) (r : Γ →* GL (Fin n) O) (χ : ℕ → (Γ →* Oˣ)) (hc : LatticeContinuous r)
    (hs : IsSSRep (mapRep (algebraMap O (FractionRing O)) r)) {T : Γ → L} (hT : IsChar T)
    (h : ∀ g, φ (algebraMap O _ ((r g : GL (Fin n) O) : Matrix (Fin n) (Fin n) O).trace) =
      T g + ∑ c : Fin t, φ (algebraMap O _ ((χ (c.1 + 1) g : Oˣ) : O))) :
    ∃ ρ : Γ →* GL (Fin a) O, IsoBlock r ρ χ t ∧ BlockSemisimple ρ χ t ∧ LatticeContinuous ρ := by sorry
