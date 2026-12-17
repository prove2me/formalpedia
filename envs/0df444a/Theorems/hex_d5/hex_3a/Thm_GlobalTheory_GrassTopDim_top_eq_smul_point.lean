-- Prove2me | Theorems.hex_d5.hex_3a.Thm_GlobalTheory_GrassTopDim_top_eq_smul_point
-- name    : GlobalTheory.GrassTopDim.top_eq_smul_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:28:02.146618+00:00
-- url     : https://prove2.me/theorems/d53a4305-00de-573c-948f-6a54f0edafb2
-- title:
--   Grass Top Dim: top eq smul point
-- statement:
--   The Grass Top Dim construction uses the top eq smul point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductTopDegreeEqSmulPointClass.lean#L58-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductTopDegreeEqSmulPointClass.lean#L58-L109

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_d6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormEqMulPointClassValueStatement
import Definitions.hex_1f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductTopDegreeEqSmulPointClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
open GlobalTheory GlobalTheory.GrassTopDim
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem GlobalTheory.GrassTopDim.top_eq_smul_point : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (Q : MvPolynomial ((E →+* ℂ) × ℕ) ℝ),
    IsWeightedHomogeneous Prod.snd Q (Fintype.card (GlobalTheory.AllWt.Psi H) * (Dw.p * Dw.q)) →
      ∃ c : ℝ, Q - C c * pointPoly H Dw ∈ relIdeal H Dw := by sorry
