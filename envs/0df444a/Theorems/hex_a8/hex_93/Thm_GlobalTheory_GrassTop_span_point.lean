-- Prove2me | Theorems.hex_a8.hex_93.Thm_GlobalTheory_GrassTop_span_point
-- name    : GlobalTheory.GrassTop.span_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:31:31.289496+00:00
-- url     : https://prove2.me/theorems/a893804e-2c15-54f7-bbd6-331c1f610c4b
-- title:
--   Grass Top: span point
-- statement:
--   The Grass Top construction uses the span point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleFormEqMulPointClassValue.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleFormEqMulPointClassValue.lean#L90-L96

import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGrassmannianRelationIdealSupMonomialSpanStatement
import Definitions.hex_4b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormProdGrassmannianBasisCopiesStatement
import Definitions.hex_cd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormKillsGrassmannianRelationCopiStatement
import Definitions.hex_80.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormEqMulPointClassValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical

theorem GlobalTheory.GrassTop.span_point : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (P : MvPolynomial ((E →+* ℂ) × ℕ) ℝ), ∃ β : ℝ, ∀ Θ : MvPolynomial ((E →+* ℂ) × ℕ) ℝ →ₗ[ℝ] ℝ,
      GlobalTheory.Schubert.admitted H Dw Θ → Θ P = β * Θ (GlobalTheory.LieBase.pointPoly H Dw) := by sorry
