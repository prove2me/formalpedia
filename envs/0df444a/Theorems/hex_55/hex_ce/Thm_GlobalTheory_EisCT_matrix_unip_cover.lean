-- Prove2me | Theorems.hex_55.hex_ce.Thm_GlobalTheory_EisCT_matrix_unip_cover
-- name    : GlobalTheory.EisCT.matrix_unip_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:57:08.305491+00:00
-- url     : https://prove2.me/theorems/55ce8a9b-0fa4-5cbf-96df-aa701dd295ab
-- title:
--   Eis CT: matrix unip cover
-- statement:
--   The Eis CT construction uses the matrix unip cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalRationalTranslate.lean#L18-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalRationalTranslate.lean#L18-L79

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_14.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalRationalTranslate
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open Formalism.UG (cT cT_mul cT_one)
open GlobalTheory GlobalTheory.EisCT

theorem GlobalTheory.EisCT.matrix_unip_cover {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] (s : A →+* A)
    (hs : ∀ a, s (s a) = a) (hsc : Continuous s) {n r : ℕ} (J Ji : Matrix (Fin n) (Fin n) A) (hJ : cT s J = J)
    (hJi : J * Ji = 1) (C D : Matrix (Fin n) (Fin r) A) (xx : cT s C * J * C = 0) (yy : cT s D * J * D = 0)
    (xy : cT s C * J * D = 1) (h : A) (hh : h + h = 1) (S₀ : Subring (Matrix (Fin n) (Fin n) A))
    (hS : ∀ M ∈ S₀, cT s M ∈ S₀) (hJS : J ∈ S₀) (hJiS : Ji ∈ S₀) (hCD : C * cT s D ∈ S₀)
    (hhS : Matrix.scalar (Fin n) h ∈ S₀) (K : Set (Matrix (Fin n) (Fin n) A)) (hK : IsCompact K)
    (hKs : ∀ M, ∃ y ∈ S₀, M - y ∈ K) :
    ∃ K' : Set (GL (Fin n) A), IsCompact K' ∧ (∀ g ∈ K', cT s g.1 * J * g.1 = J) ∧
      ∀ g : GL (Fin n) A, cT s g.1 * J * g.1 = J → (g.1 - 1) * C = 0 →
        (∃ B : Matrix (Fin r) (Fin n) A, (g.1 - 1) * (1 - D * (cT s C * J)) = C * B) →
        ∃ γ : GL (Fin n) A, cT s γ.1 * J * γ.1 = J ∧ (γ.1 - 1) * C = 0 ∧
          (∃ B : Matrix (Fin r) (Fin n) A, (γ.1 - 1) * (1 - D * (cT s C * J)) = C * B) ∧ γ.1 ∈ S₀ ∧ (γ⁻¹).1 ∈ S₀ ∧ γ * g ∈ K' := by sorry
