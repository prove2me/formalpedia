-- Prove2me | Theorems.hex_68.hex_02.Thm_GlobalTheory_CompanionTheory_RgTransport_sub_raise
-- name    : GlobalTheory.CompanionTheory.RgTransport.sub_raise
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:28.18115+00:00
-- url     : https://prove2.me/theorems/6802d307-2460-505e-b729-709fddbd683d
-- title:
--   Rg Transport: sub raise
-- statement:
--   The Rg Transport construction uses the sub raise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTransport.lean#L318-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTransport.lean#L318-L396

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_87.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviSubspaceInvariantUnderBlocksStatement
import Definitions.hex_92.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalueStatement
import Definitions.hex_b8.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorQuotientQuantumDeterminantEigenStatement
import Definitions.hex_1b.hex_4b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTransport
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgTransport.sub_raise (hS : StepChar) (hT : TensDecomp) (Y Y' : GMod n) (d : Fin 3 → ℕ) (h : ∑ i, d i = n)
    (S1 S2 : Submodule ℂ (Module.Dual ℂ Y.V)) (T1 T2 : Submodule ℂ (Module.Dual ℂ Y'.V))
    (hS1 : ∀ a b, ∀ φ ∈ S1, (Y.E a b).dualMap φ ∈ S1) (hS2 : ∀ a b, ∀ φ ∈ S2, (Y.E a b).dualMap φ ∈ S2)
    (hT1 : ∀ a b, ∀ φ ∈ T1, (Y'.E a b).dualMap φ ∈ T1) (hT2 : ∀ a b, ∀ φ ∈ T2, (Y'.E a b).dualMap φ ∈ T2)
    (θ : Fin n → Module.Dual ℂ Y.V →ₗ[ℂ] Module.Dual ℂ Y'.V)
    (hθ : ∀ a b p φ, (Y'.E b a).dualMap (θ p φ) = θ p ((Y.E b a).dualMap φ) + if p = b then θ a φ else 0)
    (hθ1 : ∀ p, ∀ φ ∈ S1, θ p φ ∈ T1) (hθ2 : ∀ p, ∀ φ ∈ S2, θ p φ ∈ T2)
    (χ : Fin n → ℂ) (L : Fin n → Fin 3) (hL : ∀ i, (univ.filter fun s => L s = i).card = d i)
    (φ : Module.Dual ℂ Y.V) (hφ : φ ∈ S1)
    (hk : ∀ p q, blk (stdBlocks d h) p < blk (stdBlocks d h) q → (Y.E p q).dualMap φ ∈ S2)
    (hq : ∀ i c, (Qd Y d h i c).dualMap φ - plab χ L i c • φ ∈ S2) (p0 : Fin n) (hne : θ p0 φ ∉ T2)
    (χ'' : Fin n → ℂ) (hchar : HasChar Y' χ'') :
    ∃ ψ ∈ T1, ψ ∉ T2 ∧ (∀ p q, blk (stdBlocks d h) p < blk (stdBlocks d h) q → (Y'.E p q).dualMap ψ ∈ T2) ∧
      ∃ r, (∀ i c, (Qd Y' d h i c).dualMap ψ - plab (χ + Pi.single r 1) L i c • ψ ∈ T2) ∧
        ∀ c, Formalism.QuantumDeterminants.capP (χ + Pi.single r 1) c = Formalism.QuantumDeterminants.capP χ'' c := by sorry
