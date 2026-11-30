-- Prove2me | Theorems.hex_73.hex_81.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCosetIntegralCuspSeries_complex
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalCosetIntegralCuspSeries_complex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T02:23:17.027149+00:00
-- url     : https://prove2.me/theorems/73818a17-1747-4a8f-a9e4-3edbedda1859
-- title:
--   Tanner Lifted Product: lps Original Coset Integral Cusp Series complex
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Coset Integral Cusp Series complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalCoprimeModularReduction.lean#L126-L141
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalCoprimeModularReduction.lean#L126-L141

import Definitions.hex_7d.hex_87.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerAffineModel
import Definitions.hex_7b.hex_64.Def_QEC_Coding_ExpanderCodes_LPSOriginalCosetCuspSeries
import Definitions.hex_10.hex_e3.Def_QEC_Coding_ExpanderCodes_LPSOriginalAnalyticCuspLocalization
import Definitions.hex_5f.hex_70.Def_QEC_Coding_ExpanderCodes_LPSOriginalCoprimeModularReduction
set_option autoImplicit false
open Filter Topology
open scoped UpperHalfPlane MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
attribute [local instance] lpsOriginalLevelPhasePrime_isMaximal
attribute [local instance] lpsOriginalLevelPhaseResidue_field

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalCosetIntegralCuspSeries_complex
    (N : ℕ) (hN : 0 < N) (x : LPSOriginalCuspIndex N) :
    lpsOriginalCuspCoefficientMap (lpsOriginalLevelPhaseRing N).val.toRingHom
      (lpsOriginalCosetIntegralCuspSeries N hN x) =
      lpsOriginalAnalyticCuspLocalizedTaylor (lpsOriginalAnalyticCosetBranch N hN x) := by sorry
