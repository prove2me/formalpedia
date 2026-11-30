-- Prove2me | Theorems.hex_5f.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_theorem_S_of_column_estimates
-- name    : Formalism.MainNotions.BridgeLemma.theorem_S_of_column_estimates
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:02:00.574726+00:00
-- url     : https://prove2.me/theorems/5ff992d3-b7a1-518c-a845-da8e689c7b64
-- title:
--   Bridge Lemma: theorem S of column estimates
-- statement:
--   The Bridge Lemma construction uses the theorem S of column estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L312-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L312-L324

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.MainNotions.BridgeLemma.theorem_S_of_column_estimates {large₂ : SizeData₂ D} {X : TermTie D} {Cw : ℝ} {Y : ∀ u u', LoopTie D large₂ X u u' Cw} {Z : TermLocs D X}
    {cN : D.what₂.Word → D.what₂.Word → ℝ} {Vm : ValMap D.R.k D.R.rS}
    {Ca Cq C0 C' Cl Cg cb Cu cT CT CA CA' Ce₀ Ce : ℝ}
    (hCA : 0 ≤ CA) (hCl : 8 ≤ Cl) (hm8 : (8 : ℝ) ≤ D.R.m) (hCAm : 128 * |CA| ≤ D.R.m)
    (s1 : AmplitudeIsBesselCoefficient D large₂ X Cw Y) (s3 : DensityBound D X Z Ce₀) (s4 : ColumnDominationBound D large₂ X Cw Y Z cN Vm)
    (s5 : ConstantBoundAlt D large₂ X Cw Y Z cN) (hAl : (1 + eSum D Ce₀) * Real.exp (8 * qS D) ≤ 1 + eSum D Ce) :
    IntegralityFromMetric D large₂ X Cw Y Z cN Vm Ca Cq C0 C' Cl Cg cb Cu cT CT CA CA' Ce := by sorry
