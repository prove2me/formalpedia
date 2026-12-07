-- Prove2me | Theorems.hex_4b.hex_c3.Thm_GlobalTheory_FibreVanish_fibre_bilinear_form_vanishes_rank
-- name    : GlobalTheory.FibreVanish.fibre_bilinear_form_vanishes_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:14:42.815788+00:00
-- url     : https://prove2.me/theorems/4bc3a2f1-7e6a-595d-a568-73f1f983bcf9
-- title:
--   Fibre Vanish: fibre bilinear form vanishes rank
-- statement:
--   The Fibre Vanish construction uses the fibre bilinear form vanishes rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearFullRankVanishes.lean#L85-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearFullRankVanishes.lean#L85-L172

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_dd.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAddHaarMatrixSpace
import Definitions.hex_3c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantFormZeroStatement
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjectionStatement
import Definitions.hex_64.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureAdditiveAutomorphismScaleStatement
import Definitions.hex_0b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankExtensionIntegralExistsStatement
import Definitions.hex_3d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearFullRankVanishes
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FibreVanish
open GlobalTheory.SplitFlip Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FibreVanish.fibre_bilinear_form_vanishes_rank (hKP : GlobalTheory.ThK.KP) (ρ e d : ℕ) (ν : kˣ →* ℂˣ) (ϖ : kˣ) (hd : ρ + e < d) (he : 0 < e)
    (hs : GlobalTheory.SmGL.IsSmoothChar ν) (hu : GlobalTheory.SmGL.IsUnitaryChar ν)
    (hr : ∀ m : ℕ, 0 < m → ∀ r : ℝ, ((ν ϖ : ℂ)) ^ m ≠ (r : ℂ))
    (Bf : fullRk k (ρ + e) d →ₗ[ℂ] fullRk k ρ d →ₗ⋆[ℂ] ℂ)
    (h1 : ∀ (g : GL (Fin (ρ + e)) k) (Ψ₁ Ψ₁' : fullRk k (ρ + e) d) (Ψ₂ : fullRk k ρ d),
      Ψ₁'.1 = lact ν g Ψ₁.1 → Bf Ψ₁' Ψ₂ = Bf Ψ₁ Ψ₂)
    (h2 : ∀ h : GL (Fin d) k, ∃ m : ℝ, 0 < m ∧ ∀ (Ψ₁ Ψ₁' : fullRk k (ρ + e) d) (Ψ₂ Ψ₂' : fullRk k ρ d),
      Ψ₁'.1 = (fun Y => Ψ₁.1 (Y * h.1)) → Ψ₂'.1 = (fun Y => Ψ₂.1 (Y * h.1)) → (m : ℂ) * Bf Ψ₁' Ψ₂' = Bf Ψ₁ Ψ₂) :
    ∀ Ψ₁ Ψ₂, Bf Ψ₁ Ψ₂ = 0 := by sorry
