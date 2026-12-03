-- Prove2me | Theorems.hex_c1.hex_c7.Thm_GlobalTheory_PicCech_descMod_eq_span_iff
-- name    : GlobalTheory.PicCech.descMod_eq_span_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T19:44:08.798937+00:00
-- url     : https://prove2.me/theorems/c1c7bff1-c5e4-562a-b9f9-b0e5286a641c
-- title:
--   Pic Cech: desc Mod eq span iff
-- statement:
--   The Pic Cech construction uses the desc Mod eq span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicFaithfullyFlatDescentUnitCocycles.lean#L66-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicFaithfullyFlatDescentUnitCocycles.lean#L66-L102

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqIStatement
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopMulDescendedSubmoduleOfUnitCocycleEqTopStatement
import Definitions.hex_d7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDescentCocycleDescendedSubmoduleEqStatement
import Definitions.hex_fc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicFaithfullyFlatDescentUnitCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.PicCech
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.PicCech.descMod_eq_span_iff [Module.FaithfullyFlat A B] {u : (B ⊗[A] B)ˣ} (hu : UCoc A B u) :
    (∃ x : Bˣ, Submodule.spanSingleton A (x : B) = descMod A B u) ↔
      ∃ w : Bˣ, (u : B ⊗[A] B) * (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) w =
        (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) w := by sorry
