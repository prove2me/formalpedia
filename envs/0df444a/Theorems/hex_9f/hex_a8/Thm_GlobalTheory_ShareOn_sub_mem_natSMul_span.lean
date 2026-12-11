-- Prove2me | Theorems.hex_9f.hex_a8.Thm_GlobalTheory_ShareOn_sub_mem_natSMul_span
-- name    : GlobalTheory.ShareOn.sub_mem_natSMul_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T21:15:56.107024+00:00
-- url     : https://prove2.me/theorems/9fa8e248-51a6-5fac-846b-d1d97e9651ed
-- title:
--   Share On: sub mem nat SMul span
-- statement:
--   The Share On construction uses the sub mem nat SMul span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniqueUpToTargetGroup.lean#L141-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniqueUpToTargetGroup.lean#L141-L163

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_98.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroup
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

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
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.ShareOn
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

theorem GlobalTheory.ShareOn.sub_mem_natSMul_span (A : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (L' Λ : Submodule (𝓞 E) (Fin r → E))
    (hΛ : Λ = Submodule.span (𝓞 E) {v | ∃ a ∈ A, ∃ u ∈ L', v = a • u}) (ε : Matrix (Fin r) (Fin r) E) (M : ℕ)
    (h : ∀ w ∈ L', ∃ y ∈ L', ε *ᵥ w - w = (M : E) • y) :
    ∀ x ∈ Λ, ∃ y ∈ Λ, ε *ᵥ x - x = (M : E) • y := by sorry
