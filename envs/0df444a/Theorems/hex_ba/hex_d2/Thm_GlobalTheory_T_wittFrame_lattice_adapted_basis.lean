-- Prove2me | Theorems.hex_ba.hex_d2.Thm_GlobalTheory_T_wittFrame_lattice_adapted_basis
-- name    : GlobalTheory.T.wittFrame_lattice_adapted_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:08:08.654841+00:00
-- url     : https://prove2.me/theorems/bad285de-b006-5257-8ef4-5d027d6a6c31
-- title:
--   T: witt Frame lattice adapted basis
-- statement:
--   The T construction uses the witt Frame lattice adapted basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLatticeAdaptedBasisStatement.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLatticeAdaptedBasisStatement.lean#L15-L26

import Mathlib
import Definitions.hex_c1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLatticeAdaptedBasis
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLatticeAdaptedBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wittFrame_lattice_adapted_basis : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1 + 1)) E)
    (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)),
    IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → IsHermND σ J → IsWittFrame σ J X Y →
    GlobalTheory.EisLine.IsAdapted σ J X Y L a →
    ∃ (m : ℕ) (ι : (Fin m → E) →ₗ[E] (Fin n → E)) (J₀ : Matrix (Fin m) (Fin m) E)
      (X₀ Y₀ : Matrix (Fin m) (Fin (r + 1)) E) (L₀ : Submodule (𝓞 E) (Fin m → E)) (a₀ : GL (Fin m) (AF F ⊗[F] E)),
      m + 2 = n ∧ IsHermND σ J₀ ∧ IsWittFrame σ J₀ X₀ Y₀ ∧ GlobalTheory.EisLine.IsAdapted σ J₀ X₀ Y₀ L₀ a₀ ∧
      (∀ u v, hE σ J₀ u v = hE σ J (ι u) (ι v)) ∧
      (∀ z, hE σ J (GlobalTheory.EisMidHt.firstColumn X) z = 0 → hE σ J (GlobalTheory.EisMidHt.firstColumn Y) z = 0 → ∃ u, ι u = z) ∧
      ∀ u, GlobalTheory.EisMidHt.ht L₀ a₀ (GlobalTheory.EisMidHt.adVec F u) = GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (ι u)) := by sorry
