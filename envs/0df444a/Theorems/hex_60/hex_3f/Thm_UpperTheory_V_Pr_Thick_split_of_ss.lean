-- Prove2me | Theorems.hex_60.hex_3f.Thm_UpperTheory_V_Pr_Thick_split_of_ss
-- name    : UpperTheory.V.Pr.Thick.split_of_ss
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T21:01:54.578385+00:00
-- url     : https://prove2.me/theorems/603f6ef6-f7af-55dd-8125-e9f8e37e6f94
-- title:
--   Thick: split of ss
-- statement:
--   The Thick construction uses the split of ss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ThickAlg.lean#L289-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ThickAlg.lean#L289-L358

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick
variable {κ K G : Type} [Field κ] [Field K] [Group G]

theorem UpperTheory.V.Pr.Thick.split_of_ss [IsAlgClosed κ] (j : κ →+* K) (σ : G →* Matrix (Fin 3) (Fin 3) K)
    (hσ : ∀ g, σ g 1 0 = 0 ∧ σ g 1 2 = 0) (D : GDet 3 κ G) (h : D.map j = GDet.ofRep σ)
    (I : TwoSidedIdeal (MonoidAlgebra κ G)) (hI : ∀ y ∈ I, th j σ y = 0)
    (hss : IsSemisimpleRing I.ringCon.Quotient) :
    ∃ y : Fin 3 → K, y 1 = 1 ∧ ∀ g, σ g *ᵥ y = σ g 1 1 • y := by sorry
