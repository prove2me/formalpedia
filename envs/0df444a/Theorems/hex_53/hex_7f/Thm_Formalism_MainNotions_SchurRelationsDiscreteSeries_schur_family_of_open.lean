-- Prove2me | Theorems.hex_53.hex_7f.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_schur_family_of_open
-- name    : Formalism.MainNotions.SchurRelationsDiscreteSeries.schur_family_of_open
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:23:25.049597+00:00
-- url     : https://prove2.me/theorems/537fbe2f-37c8-4311-a9bb-bfbe5501be90
-- title:
--   Schur Relations Discrete Series: schur family of open
-- statement:
--   The Schur Relations Discrete Series construction uses the schur family of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SchurRelationsDiscreteSeries.lean#L1042-L1058
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SchurRelationsDiscreteSeries.lean#L1042-L1058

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
import Theorems.hex_58.hex_ce.Thm_Formalism_MainNotions_LevelRaisingOperators_RulesOpen_hyp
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.LocalBesselAndTopKernel Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.SchurRelationsDiscreteSeries.schur_family_of_open {eps : ℝ} (Fm : FamP eps) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)) (Cw : ℝ)
    (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) u u', LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' Cw)
    (Z : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), TermLocs (Fm.D x i) (X x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ) (Vm : ∀ k r, ValMap k r)
    {C0 Cg cb Cu cT CT Ca Cq CA CA' Ce : ℝ} (hCA : 0 ≤ CA) (hCl : 8 ≤ sCl Fm) (hCe : 8 ≤ Ce)
    (S : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      hyp (Fm.D x i) (Fm.L x i) C0 (sC' Fm) (sCl Fm) Cg cb Cu cT CT →
        AmplitudeIsBesselCoefficient (Fm.D x i) (Fm.L x i) (X x hx i) Cw (Y x hx i) ∧
        ColumnDecomposition (Fm.D x i) (Fm.L x i) (X x hx i) Cw (Y x hx i) (Vm _ _) ∧
        ParamsBound (Fm.D x i) (Fm.L x i) (X x hx i) Cw (Y x hx i) (Z x hx i) (cN x i)) :
    PeriodFamilyStatement Fm X Cw Y Z cN Vm C0 Cg cb Cu cT CT Ca Cq CA CA' Ce := by sorry
