-- Prove2me | Theorems.hex_d5.hex_fb.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_MMv_le
-- name    : Formalism.MainNotions.SchurRelationsDiscreteSeries.MMv_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:19:15.87176+00:00
-- url     : https://prove2.me/theorems/d5fbf1df-bfc4-5165-b57e-8f785ea01d90
-- title:
--   Schur Relations Discrete Series: MMv le
-- statement:
--   The Schur Relations Discrete Series construction uses the MMv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SchurRelationsDiscreteSeries.lean#L1264-L1281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SchurRelationsDiscreteSeries.lean#L1264-L1281

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.MainNotions.UniformConstantsAndStatements ValuativeRel IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}

theorem Formalism.MainNotions.SchurRelationsDiscreteSeries.MMv_le (hWe : LocalBesselAndTopKernel.AdmittedWeylDimension) {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 CS : ℝ}
    (hS : UnitaryVolumeMass.stSchur D large₂ C' Cl Cg cb Cu cT CT C0 0 CS) (hH : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0)
    {τ : D.what₂.Tau} {u u' : D.what₂.Word} {θ : ℝ} (hθ : 0 < θ) {W : LocW D.R.k D.R.rS} (hW : GoodW D τ u u' θ W)
    {A : LocS W} (hA : GoodS D (lamD D τ) A) (hdeg : A.deg = D.dsig τ)
    {μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ} (hsec : IsSection D.R.k D.R.rS W.z W.z' μsec) :
    MMv D u u' A μsec ≤ ENNReal.ofReal (θ ^ 2) * (ENNReal.ofReal (schurB D u u' τ) *
      ENNReal.ofReal (large₂.sc.b ^ (CS * (D.R.m : ℝ) ^ 2))) := by sorry
