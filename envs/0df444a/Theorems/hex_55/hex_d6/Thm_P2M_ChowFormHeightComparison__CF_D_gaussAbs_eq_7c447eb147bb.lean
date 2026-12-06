-- Prove2me | Theorems.hex_55.hex_d6.Thm_P2M_ChowFormHeightComparison__CF_D_gaussAbs_eq_7c447eb147bb
-- name    : P2M_ChowFormHeightComparison__CF_D_gaussAbs_eq_7c447eb147bb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:11:36.958426+00:00
-- url     : https://prove2.me/theorems/55d6b638-1515-578a-8d7b-ad663f455897
-- title:
--   P2 M Chow Form Height Comparison  CF D gauss Abs eq 7c447eb147bb: P2 M Chow Form Height Comparison  CF D gauss Abs eq 7c447eb147bb
-- statement:
--   The P2 M Chow Form Height Comparison  CF D gauss Abs eq 7c447eb147bb construction uses the P2 M Chow Form Height Comparison  CF D gauss Abs eq 7c447eb147bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FormHeightOneEq.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FormHeightOneEq.lean#L18-L28

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_2b.hex_78.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TotalDegreeLinSubstLe
import Definitions.hex_6f.hex_2a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_FormHeightGen
import Definitions.hex_fe.hex_2c.Def_Development_WeilBound_CoreStatements_NefModelVolumes_ChowFormOfIntegralVersion
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_4d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsImageHeightUnique
import Definitions.hex_ee.hex_ac.Def_ReciprocityTheory_SemistableReduction_SJCoreD
import Definitions.hex_e0.hex_1e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FormHeightOneEq
import Theorems.hex_9d.hex_d7.Thm_GlobalTheory_HeightZeroCompare_gaussAbs_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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

theorem P2M_ChowFormHeightComparison__CF_D_gaussAbs_eq_7c447eb147bb {K : Type} [Field K] [NumberField K] {ι : Type} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (f : MvPolynomial ι K) :
    ReciprocityTheory.MultiplicativeHeights.gaussAbs (FinitePlace.equivHeightOneSpectrum.symm v) f = gaussNorm v f := by sorry

alias «ChowFormHeightComparison₂».«CF».«D».«gaussAbs_eq» := P2M_ChowFormHeightComparison__CF_D_gaussAbs_eq_7c447eb147bb
