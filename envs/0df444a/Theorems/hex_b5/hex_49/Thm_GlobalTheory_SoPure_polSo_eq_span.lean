-- Prove2me | Theorems.hex_b5.hex_49.Thm_GlobalTheory_SoPure_polSo_eq_span
-- name    : GlobalTheory.SoPure.polSo_eq_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:04:10.149541+00:00
-- url     : https://prove2.me/theorems/b54956a1-abc2-5169-9eb2-7d7cac164d3b
-- title:
--   So Pure: pol So eq span
-- statement:
--   The So Pure construction uses the pol So eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearUpdate.lean#L112-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearUpdate.lean#L112-L138

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SoPure
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.SoPure.polSo_eq_span (B : Base F E) (M : Model σ Y W)
    (hstd : ∀ᶠ w in Filter.cofinite, M.vac w = Set.indicator {x | ∀ i, x i ∈ w.adicCompletionIntegers F} 1) :
    PolData B M ⊓ M.So B.ψ B.τ₁ = Submodule.span ℂ {Φ | ∃ f ∈ M.Pol B.ψ B.emb, ∃ φ : ∀ w : Pl F, (Fin n × Fin d → Fv F w) → ℂ,
      (∀ w, φ w ∈ SB _) ∧ (∀ᶠ w in Filter.cofinite, φ w = M.vac w) ∧ φ B.v₁ ∈ M.SoLoc B.ψ B.τ₁ ∧
        Φ = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ} := by sorry
