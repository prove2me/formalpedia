-- Prove2me | Theorems.hex_b3.hex_07.Thm_GlobalTheory_CompanionTheory_RgBaseCnt_asym_of
-- name    : GlobalTheory.CompanionTheory.RgBaseCnt.asym_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:36:34.073563+00:00
-- url     : https://prove2.me/theorems/b30720df-2fcc-5593-8492-7c317913a1fd
-- title:
--   Rg Base Cnt: asym of
-- statement:
--   The Rg Base Cnt construction uses the asym of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountingFormulaOfComponents.lean#L86-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountingFormulaOfComponents.lean#L86-L129

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormulaOfComponents
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBaseCnt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.CompanionTheory.RgBaseCnt.asym_of {H : Subgroup (AF F)ˣ} (hH : IsH σ H) {r : ℝ → (AF F)ˣ} (f : (AF F)ˣ → ℝ≥0∞)
    (hr : ∀ ε : ℝ, 0 < ε → r ε * r ε = r (ε ^ 2))
    (M : (AF F ⊗[F] E)ˣ → ℝ≥0∞) (c : ℝ≥0∞)
    (hM : ∀ x n, IsNm σ x n → M x = th f n) (hoff : ∀ a, a ∉ H → f a = 0)
    (hb : ∃ C : ℝ≥0, ∀ x n, IsNm σ x n → ENNReal.ofReal (md n) * M x ≤ C)
    (hv : ∃ R : ℝ, ∀ x n, IsNm σ x n → R < md n → M x = 0)
    (hl : ∀ x n, IsNm σ x n → Tendsto (fun ε : ℝ => ENNReal.ofReal (md (n * r (ε ^ 2))) *
      M (x * Units.map (Algebra.TensorProduct.includeLeft : AF F →ₐ[F] AF F ⊗[F] E).toMonoidHom (r ε))) (𝓝[>] 0) (𝓝 c)) :
    Asym r H f c := by sorry
