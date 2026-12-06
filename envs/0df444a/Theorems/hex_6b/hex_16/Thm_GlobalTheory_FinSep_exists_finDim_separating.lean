-- Prove2me | Theorems.hex_6b.hex_16.Thm_GlobalTheory_FinSep_exists_finDim_separating
-- name    : GlobalTheory.FinSep.exists_finDim_separating
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:06:15.395977+00:00
-- url     : https://prove2.me/theorems/6b161eaf-1fe0-5d56-a745-45d643396caa
-- title:
--   Fin Sep: exists fin Dim separating
-- statement:
--   The Fin Sep construction uses the exists fin Dim separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparatePointsSmoothFiniteSpan.lean#L38-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparatePointsSmoothFiniteSpan.lean#L38-L150

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_68.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparatePointsSmoothFiniteSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.FinSep

theorem GlobalTheory.FinSep.exists_finDim_separating : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ Kc : Subgroup (GAd σ J), IsCompact (Kc : Set (GAd σ J)) → ∀ x ∈ Kc, ∀ y ∈ Kc, projFin σ J x ≠ projFin σ J y →
      ∃ V : Submodule ℂ (GAd σ J → ℂ), FiniteDimensional ℂ V ∧
        (∀ w ∈ V, Continuous w ∧ GlobalTheory.UAut.IsSm σ J w ∧
          (∃ U : Subgroup (GAd σ J), IsOpen (U : Set (GAd σ J)) ∧ ∀ u ∈ U, u ∈ finPts σ J → ∀ g, w (g * u) = w g) ∧
          ∀ k ∈ Kc, (fun g => w (k * g)) ∈ V ∧ (fun g => w (g * k)) ∈ V) ∧ ∃ f ∈ V, f x ≠ f y := by sorry
