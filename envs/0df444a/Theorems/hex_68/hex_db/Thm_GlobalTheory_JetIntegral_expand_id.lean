-- Prove2me | Theorems.hex_68.hex_db.Thm_GlobalTheory_JetIntegral_expand_id
-- name    : GlobalTheory.JetIntegral.expand_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:15:53.662685+00:00
-- url     : https://prove2.me/theorems/68db4704-6bfb-5a76-b991-9e8ba5158997
-- title:
--   Jet Integral: expand id
-- statement:
--   The Jet Integral construction uses the expand id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicValNonneg.lean#L73-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicValNonneg.lean#L73-L93

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicValNonneg
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD)
open GlobalTheory GlobalTheory.JetIntegral

theorem GlobalTheory.JetIntegral.expand_id {I : Type} [Fintype I] (D x m C e : ℂ) (a b A : I → ℂ) (κ : I → ℕ) (k : ℕ)
    (hm : m ≠ 0) (he : e ≠ 0) (ha : ∀ i, a i ≠ 0) (hA : ∀ i, A i ≠ 0)
    (h : C ^ k * x = m * D * ∏ i, (e * A i) ^ κ i) :
    D * ∏ i, ((b i / a i) ^ κ i / a i ^ k) = x * m⁻¹ * (C / ∏ i, a i) ^ k * ∏ i, (e⁻¹ * (b i / (a i * A i))) ^ κ i := by sorry
