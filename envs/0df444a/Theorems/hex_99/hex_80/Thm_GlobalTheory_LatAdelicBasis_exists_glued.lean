-- Prove2me | Theorems.hex_99.hex_80.Thm_GlobalTheory_LatAdelicBasis_exists_glued
-- name    : GlobalTheory.LatAdelicBasis.exists_glued
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:21:49.528069+00:00
-- url     : https://prove2.me/theorems/9980b72c-dfa4-5df7-ae9f-e3567cd0f7a0
-- title:
--   Lat Adelic Basis: exists glued
-- statement:
--   The Lat Adelic Basis construction uses the exists glued property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeBasisHermitianSpace.lean#L17-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeBasisHermitianSpace.lean#L17-L82

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegral
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatAdelicBasis
open NumberField IsDedekindDomain
open scoped TensorProduct Matrix

theorem GlobalTheory.LatAdelicBasis.exists_glued {O E R : Type} [CommRing O] [Field E] [Algebra O E] [CommRing R] (φ : E →+* R) (S : Subring R)
    (hO : ∀ o : O, φ (algebraMap O E o) ∈ S) {n : ℕ} (L : Submodule O (Fin n → E)) (N k : ℕ) (γ : GL (Fin n) E)
    (h1 : ∀ j, (N : E) • (Pi.single j 1 : Fin n → E) ∈ L)
    (h2 : ∀ x ∈ L, ∀ i, ∃ o : O, (N : E) * x i = algebraMap O E o)
    (h3 : ∀ j, (fun i => γ.val i j) ∈ L)
    (h4 : ∀ x ∈ L, ∀ i, ∃ o : O, (k : E) * ((γ⁻¹).val *ᵥ x) i = algebraMap O E o)
    (e f u : R) (he : e ∈ S) (hf : f ∈ S) (hu : u ∈ S) (hee : e * e = e) (hef : 1 - e = N * f)
    (heu : e * k * u = e) :
    ∃ β : GL (Fin n) R, ∀ z : Fin n → R,
      z ∈ Submodule.span S ((fun x : Fin n → E => fun i => φ (x i)) '' (L : Set (Fin n → E))) ↔
        ∀ i, ((β⁻¹).val *ᵥ z) i ∈ S := by sorry
