-- Prove2me | Theorems.hex_65.hex_cb.Thm_P2M_ChowFormHeightComparison__CF_D_mean_eq_mahler_96db3284081d
-- name    : P2M_ChowFormHeightComparison__CF_D_mean_eq_mahler_96db3284081d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:22:27.882395+00:00
-- url     : https://prove2.me/theorems/65cb61a6-2091-5374-af6d-cfd66ff4cc6a
-- title:
--   P2 M Chow Form Height Comparison  CF D mean eq mahler 96db3284081d: P2 M Chow Form Height Comparison  CF D mean eq mahler 96db3284081d
-- statement:
--   The P2 M Chow Form Height Comparison  CF D mean eq mahler 96db3284081d construction uses the P2 M Chow Form Height Comparison  CF D mean eq mahler 96db3284081d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FormHeightOneEq.lean#L30-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FormHeightOneEq.lean#L30-L51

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

theorem P2M_ChowFormHeightComparison__CF_D_mean_eq_mahler_96db3284081d {m k : ℕ} (hm : 1 ≤ m) (h : HermNorm m) {f : MvPolynomial (Fin k × Fin m) ℂ} (hf : f ≠ 0) :
    ReciprocityTheory.MultiplicativeHeights.blockSphereMean k m (linSubst h.mat⁻¹ f) = mahler h k f := by sorry

alias «ChowFormHeightComparison₂».«CF».«D».«mean_eq_mahler» := P2M_ChowFormHeightComparison__CF_D_mean_eq_mahler_96db3284081d
