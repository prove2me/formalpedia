-- Prove2me | Theorems.hex_6c.hex_51.Thm_GlobalTheory_ShareOn_sub_mem_natSMul_of_unitary
-- name    : GlobalTheory.ShareOn.sub_mem_natSMul_of_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T21:08:36.823081+00:00
-- url     : https://prove2.me/theorems/6c510f61-b76a-5ecb-9520-7f1a61f758ff
-- title:
--   Share On: sub mem nat SMul of unitary
-- statement:
--   The Share On construction uses the sub mem nat SMul of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniqueUpToTargetGroup.lean#L48-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniqueUpToTargetGroup.lean#L48-L127

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_98.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroup
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ShareOn.sub_mem_natSMul_of_unitary (G : Matrix (Fin r) (Fin r) E) (L' : Submodule (𝓞 E) (Fin r → E))
    (hint : ∀ x ∈ L', ∀ y ∈ L', IsIntegral ℤ (herm G x y))
    (hdual : ∀ x, (∀ y ∈ L', IsIntegral ℤ (herm G x y)) → x ∈ L')
    (bar : 𝓞 E ≃+* 𝓞 E) (hbar : ∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E))
    (I : Ideal (𝓞 E)) (M : ℕ) (hM : M ≠ 0)
    (hprod : I * I.map (bar : 𝓞 E →+* 𝓞 E) = Ideal.span {(M : 𝓞 E)})
    (hcop : I ⊔ I.map (bar : 𝓞 E →+* 𝓞 E) = ⊤) (ε : GL (Fin r) E)
    (hiso : ∀ u v, herm G ((ε : Matrix (Fin r) (Fin r) E) *ᵥ u) ((ε : Matrix (Fin r) (Fin r) E) *ᵥ v) = herm G u v)
    (hlat : ∀ v, v ∈ L' ↔ (ε : Matrix (Fin r) (Fin r) E) *ᵥ v ∈ L')
    (hc : ∀ w ∈ L', (ε : Matrix (Fin r) (Fin r) E) *ᵥ w - w ∈ I • L') :
    ∀ w ∈ L', ∃ y ∈ L', (ε : Matrix (Fin r) (Fin r) E) *ᵥ w - w = (M : E) • y := by sorry
