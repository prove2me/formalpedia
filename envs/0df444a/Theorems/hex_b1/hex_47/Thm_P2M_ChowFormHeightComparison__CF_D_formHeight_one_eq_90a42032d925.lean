-- Prove2me | Theorems.hex_b1.hex_47.Thm_P2M_ChowFormHeightComparison__CF_D_formHeight_one_eq_90a42032d925
-- name    : P2M_ChowFormHeightComparison__CF_D_formHeight_one_eq_90a42032d925
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:22:09.313842+00:00
-- url     : https://prove2.me/theorems/b147d92b-7b5a-58ce-b761-a899529f3e32
-- title:
--   P2 M Chow Form Height Comparison  CF D form Height one eq 90a42032d925: P2 M Chow Form Height Comparison  CF D form Height one eq 90a42032d925
-- statement:
--   The P2 M Chow Form Height Comparison  CF D form Height one eq 90a42032d925 construction uses the P2 M Chow Form Height Comparison  CF D form Height one eq 90a42032d925 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FormHeightOneEq.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FormHeightOneEq.lean#L53-L62

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_2b.hex_78.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TotalDegreeLinSubstLe
import Definitions.hex_6f.hex_2a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_FormHeightGen
import Definitions.hex_fe.hex_2c.Def_Development_WeilBound_CoreStatements_NefModelVolumes_ChowFormOfIntegralVersion
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_4d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsImageHeightUnique
import Definitions.hex_ee.hex_ac.Def_ReciprocityTheory_SemistableReduction_SJCoreD
import Definitions.hex_e0.hex_1e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FormHeightOneEq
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
open MvPolynomial NumberField Matrix GlobalTheory.ChowHt GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.D

theorem P2M_ChowFormHeightComparison__CF_D_formHeight_one_eq_90a42032d925 {K : Type} [Field K] [NumberField K] {m k : ℕ} (hm : 1 ≤ m) (H : ArchData K m) (δ : ℕ)
    {f : MvPolynomial (Fin k × Fin m) K} (hf : f ≠ 0) :
    formHeight δ (1 : Matrix (Fin m) (Fin m) K) (fun σ => (H.normAt σ).mat⁻¹) f = chowHt H k δ f := by sorry

alias «ChowFormHeightComparison₂».«CF».«D».«formHeight_one_eq» := P2M_ChowFormHeightComparison__CF_D_formHeight_one_eq_90a42032d925
