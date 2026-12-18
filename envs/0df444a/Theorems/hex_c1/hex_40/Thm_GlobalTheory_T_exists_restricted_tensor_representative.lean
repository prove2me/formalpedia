-- Prove2me | Theorems.hex_c1.hex_40.Thm_GlobalTheory_T_exists_restricted_tensor_representative
-- name    : GlobalTheory.T.exists_restricted_tensor_representative
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:25:55.595683+00:00
-- url     : https://prove2.me/theorems/c14000a7-0c0c-53a8-84d9-4bb810bba0a0
-- title:
--   T: exists restricted tensor representative
-- statement:
--   The T construction uses the exists restricted tensor representative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRestrictedTensorRepresentativeStatement.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRestrictedTensorRepresentativeStatement.lean#L12-L17

import Mathlib
import Definitions.hex_18.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictedTensorRepresentative
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictedTensorRepresentativeStatement
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_restricted_tensor_representative : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ (φ : ∀ v : Pl F, (Fin a × Fin (a + a') → Fv F v) → ℂ) (h : UA σ G.W.J),
      (∀ w, φ w ∈ SB _) → (∀ᶠ w in cofinite, φ w = G.M.vac w) →
      ∃ l : SInf F (Fin a × Fin (a + a')) →L[ℂ] ℂ, (∀ f, l f = G.M.I om (pure f φ) h) ∧
        ∀ g ∈ UAt σ G.V (evI F), ∀ f f₁ : SInf F (Fin a × Fin (a + a')), Acts (evI F) (om (g, 1)) f f₁ → l f₁ = l f := by sorry
