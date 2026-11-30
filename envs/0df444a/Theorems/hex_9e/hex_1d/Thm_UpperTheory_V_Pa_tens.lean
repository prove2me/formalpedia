-- Prove2me | Theorems.hex_9e.hex_1d.Thm_UpperTheory_V_Pa_tens
-- name    : UpperTheory.V.Pa.tens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:02:32.872464+00:00
-- url     : https://prove2.me/theorems/9e1de0e3-4cc1-429b-8899-7705cccbd1b0
-- title:
--   Pa: tens
-- statement:
--   The Pa construction uses the tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/ToTMap.lean#L12-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/ToTMap.lean#L12-L60

import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrAlg
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDetMap
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Definitions.hex_63.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_ToTMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.CA UpperTheory.V.Pa Polynomial
open scoped TensorProduct

theorem UpperTheory.V.Pa.tens :
    ∀ {n : ℕ} {B G E : Type} [CommRing B] [Group G] [Ring E] [Algebra B E] (D : GDet n B G) (DE : Det n B E) (π : MonoidAlgebra B G →ₐ[B] E) (C : Type) [CommRing C] [Algebra B C], Function.Surjective π → DE.pull π = D.toDet → ∃ ι : MonoidAlgebra C G →ₐ[C] C ⊗[B] E, Function.Surjective ι ∧ (∀ y, ι (MonoidAlgebra.mapRingHom G (algebraMap B C) y) = 1 ⊗ₜ π y) ∧ (∀ y, ι y = 0 ↔ y ∈ TwoSidedIdeal.span (MonoidAlgebra.mapRingHom G (algebraMap B C) '' {z | π z = 0})) ∧ (DE.baseChange C).pull ι = (D.map (algebraMap B C)).toDet := by sorry
